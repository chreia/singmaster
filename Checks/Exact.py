"""Check the exact theorem with all catalogue options at the upstream path."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib

PATH = Path("FormalConjectures/Wikipedia/Singmaster.lean")
REV = "afa871bc41c37d66121cea679f4e2c3553ac5e7a"
SOURCE = "7b4f824ed769628a423faa9c61c103d294deb25bec112def720934da0382b13f"
OPTIONS = "67c4e3b4a8f14e3f68a4a7133bfe2331586918c9a7aeed70ecda4b999343bbae"
PROOF = "  exact ⟨Numerals.bound, fun t _ => ⟨solutions_finite t, Numerals.bound_all t⟩⟩\n".encode()
BASE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(data):
    return sha256(data).hexdigest()


def flatten(table, prefix=""):
    for key, value in table.items():
        name = prefix + key
        if isinstance(value, dict):
            yield from flatten(value, name + ".")
        else:
            require(isinstance(value, bool), "Unexpected catalogue option")
            yield "-D" + name + "=" + str(value).lower()


def material(root):
    upstream = BASE / "Upstream"
    source = (upstream / "Singmaster.lean.txt").read_bytes()
    config = (upstream / "lakefile.toml.txt").read_bytes()
    for line in (upstream / "SHA256SUMS").read_text().splitlines():
        expected, item = line.split("  ", 1)
        content = source if Path(item) == PATH else (config if item == "lakefile.toml" else (root / item).read_bytes())
        if item == "lake-manifest.json":
            name = b'"name": "singmaster"'
            require(content.count(name) == 1, "Unexpected package name")
            content = content.replace(name, b'"name": "formal_conjectures"')
        require(expected == digest(content), "Modified upstream file " + item)
    require(digest(source) == SOURCE, "Unexpected catalogue file")
    require(digest(config) == OPTIONS, "Unexpected catalogue options")
    answer = (root / "Singmaster.lean").read_bytes()
    expected = source.replace(b"public import FormalConjecturesUtil\n",
                              b"public import FormalConjecturesUtil\nimport Schedule.Single\n")
    expected = expected.replace(b"  sorry\n", PROOF)
    require(answer == expected, "Changes beyond proof import and proof body")
    cfg = tomllib.loads(config.decode())
    lib, = [lib for lib in cfg["lean_lib"] if lib["name"] == "FormalConjectures"]
    flags = list(flatten(cfg["leanOptions"])) + list(flatten(lib["leanOptions"]))
    require(len(flags) == 15, "Catalogue flags changed")
    project = tomllib.loads((root / "lakefile.toml").read_text())
    require(project["require"] == cfg["require"], "Changed upstream dependencies")
    require(project["leanOptions"] == cfg["leanOptions"], "Changed project options")
    require(project["defaultTargets"] == ["Singmaster"], "Unexpected build target")
    require({"name": "Singmaster"} in project["lean_lib"], "Unexpected proof library")
    for library in cfg["lean_lib"]:
        if library["name"] in ("FormalConjecturesForMathlib", "FormalConjecturesUtil"):
            require(library in project["lean_lib"], "Changed " + library["name"] + " options")
    print("Catalogue revision", REV)
    print("Catalogue SHA-256", SOURCE, flush=True)
    print("Candidate SHA-256", digest(answer), flush=True)
    print("One import and the proof body differ. Catalogue options", *flags, flush=True)
    return source, answer, flags


def compile_copy(work, name, data, flags):
    target = work / name / PATH
    target.parent.mkdir(parents=True)
    target.write_bytes(data)
    trial = subprocess.run(["lean", *flags, "-R", ".", "-o", PATH.with_suffix(".olean"), PATH],
                           cwd=work / name, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(not trial.returncode, trial.stdout)
    return trial.stdout


def compare(work, root):
    return subprocess.run(["lean", "--run", "Exact.lean", str(root)], cwd=work,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def positive(root, work, src, candidate, flags):
    work.mkdir(parents=True, exist_ok=False)
    (work / "Exact.lean").write_bytes((BASE / "Exact.lean").read_bytes())
    for name, data in [("reference", src), ("candidate", candidate)]:
        print("Compiling", name, PATH, flush=True)
        print(compile_copy(work, name, data, flags), end="", flush=True)
    trial = compare(work, root)
    require(not trial.returncode, trial.stdout)
    print(trial.stdout, end="", flush=True)


def controls(root, work, src, candidate, flags):
    work.mkdir(parents=True, exist_ok=False)
    candidate = candidate.replace(PROOF, b"  sorry\n")
    for name, old, new, message in [
        ("threshold", "t > 1 →", "t > 2 →", "Different theorem type"),
        ("column", "1 ≤ k ∧", "1 < k ∧", "Different declaration Singmaster.solutions"),
        ("open", None, None, "Unexpected axioms [Classical.choice, Quot.sound, propext, sorryAx]"),
    ]:
        area = work / name
        area.mkdir()
        (area / "Exact.lean").write_bytes((BASE / "Exact.lean").read_bytes())
        if old:
            require(candidate.count(old.encode()) == 1, "Control anchor not unique")
        data = candidate.replace(old.encode(), new.encode()) if old else candidate
        compile_copy(area, "reference", src, flags)
        compile_copy(area, "candidate", data, flags)
        trial = compare(area, root)
        require(trial.returncode and message in trial.stdout, trial.stdout[-2000:])
        print("Rejected", name, next(x for x in trial.stdout.splitlines() if message in x), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--reference-export", nargs="+")
    args = parser.parse_args()
    root = Path.cwd().resolve()
    require((root / ".lake/build/lib/lean/Singmaster.olean").is_file(), "Build the target first")
    search = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    require(all(Path(f).is_absolute() for f in search), "Run this script with lake env")
    src, candidate, flags = material(root)
    with tempfile.TemporaryDirectory() as folder:
        positive(root, Path(folder)/"positive", src, candidate, flags)
        if args.reference_export:
            out, *names = args.reference_export
            env = os.environ.copy()
            env["LEAN_PATH"] = str(Path(folder)/"positive"/"reference") + os.pathsep + env["LEAN_PATH"]
            with Path(out).open("wb") as stream:
                subprocess.run(["leanexport", "FormalConjectures.Wikipedia.Singmaster", "--", *names],
                               check=True, env=env, stdout=stream)
        if args.controls:
            controls(root, Path(folder)/"controls", src, candidate, flags)


if __name__ == "__main__":
    main()
