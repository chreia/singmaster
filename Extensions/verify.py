"""Check the official statement and optionally replay isolated proof exports."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "7b4f824ed769628a423faa9c61c103d294deb25bec112def720934da0382b13f"
TARGET = "Singmaster.singmaster"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
REFERENCE = "FormalConjectures.Wikipedia.Singmaster"
PRIMITIVES = """Quot Quot.mk Quot.lift Quot.ind Singmaster.singmaster propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam""".split()
TARGETS = [f"Singmaster.{name}" for name in """singmaster bound_all_entries eventual_eight eight_at_3003 first_eight_at_3003 occurrence_frequencies eventual_six_or_eight finite_seven central_five multiplicity_limits bounded_displacements Directions.equal_bound_choose fixed_falling_columns Directions.line_exclusion double_bound large_shifts short_collisions interior_collisions variable_power_collisions eventual_eight_iff eventual_unique_eight eventual_fibonacci eventual_fibonacci_iff limsup_eight_iff_infinite limsup_six_iff limsup_fibonacci eventual_spacing eventual_count_upper single_bound five_count four_expansion four_remainder four_next_limit four_sqrt six_count_lower six_count_location FibFamily.index_asymptotic FibFamily.value_asymptotic FibFamily.log_gap_limit FibFamily.value_spacing_iff eight_count_upper eight_spacing eight_density_iff FibFamily.spacing_ratio FibFamily.spacingFactor_gt_one eight_spacing_refined""".split()]
CHECKERS = ["leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1048576), b""):
            sha.update(data)
    return sha.hexdigest()


def check_source():
    source = (ROOT / "Main.lean").read_bytes()
    imports = b'import Schedule.Single\n'
    proof = b'  exact \xe2\x9f\xa8Numerals.bound, fun t _ => \xe2\x9f\xa8solutions_finite t, Numerals.bound_all t\xe2\x9f\xa9\xe2\x9f\xa9\n'
    require(source.count(imports) == source.count(proof) == 1, "Unexpected edits to Main.lean")
    original = source.replace(imports, b"").replace(proof, b"  sorry\n")
    require(hashlib.sha256(original).hexdigest() == PIN, "Official source mismatch")
    print("Official file recovered byte for byte after undoing the proof import and proof.", flush=True)
    manifest = ROOT / "SHA256SUMS"
    require(manifest.is_file(), "Missing SHA256SUMS")
    records = manifest.read_text().splitlines()
    require(records, "Empty SHA256SUMS")
    seen = set()
    for row in records:
        expected, filename = row.split("  ", 1)
        require(filename not in seen, "Duplicate checksum for " + filename)
        seen.add(filename)
        require((ROOT / filename).is_file(), "Missing file " + filename)
        require(digest(ROOT / filename) == expected, "Digest mismatch in " + filename)
    require({"verify.py", "lakefile.toml", "lake-manifest.json", "lean-toolchain"} <= seen,
            "Incomplete SHA256SUMS")
    print(len(records), "file digests match.", flush=True)
    return original


def lake(*args, **kwargs):
    return subprocess.run(["lake", *args], cwd=ROOT, check=True, **kwargs)


def reports(report, names):
    for name in names:
        match = re.findall("'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", report)
        require(len(match) == 1, "Expected one axiom report for " + name)
        require(sorted(a.strip() for a in match[0].split(",")) == sorted(AXIOMS),
                "Unexpected axiom list for " + name)


def build(original):
    lake("build", "Main", "Conjecture")
    ref = ROOT / ".lake" / "packages" / "formal_conjectures" / "FormalConjectures" / "Wikipedia" / "Singmaster.lean"
    require(ref.read_bytes() == original, "Installed challenge differs from pinned file")
    declaration = """import Main
/-! # The exact catalogue theorem -/
#check Singmaster.singmaster
#print axioms Singmaster.singmaster
"""
    report = lake("env", "lean", "--stdin", input=declaration, text=True, stdout=subprocess.PIPE).stdout
    print(report, end="", flush=True)
    reports(report, [TARGET])
    checks = ROOT / "Checks" / "Occurrences.lean"
    tests = re.findall(r"^#print axioms (\S+)$", checks.read_text(), re.M)
    require(len(tests) == 6, "Missing occurrence tests")
    report = lake("env", "lean", "Checks/Occurrences.lean", text=True, stdout=subprocess.PIPE).stdout
    print(report, end="", flush=True)
    reports(report, tests)
    statements = "import Conjecture\n/-! # Additional results -/\n"
    statements += "".join(f"#check {n}\n#print axioms {n}\n" for n in TARGETS[1:])
    statements += """example (t : Nat) : (Singmaster.solutions t).ncard ≤
    2^(10^250 : Nat) := (Singmaster.single_bound t).2
"""
    report = lake("env", "lean", "--stdin", input=statements, text=True, stdout=subprocess.PIPE).stdout
    print(report, end="", flush=True)
    reports(report, TARGETS[1:])


def export(path, module, targets):
    print("Exporting", module, flush=True)
    with path.open("wb") as stream:
        lake("env", "leanexport", module, "--", *targets, stdout=stream)
    require(path.stat().st_size > 1000000, "Missing or short proof export")
    print(path.name, path.stat().st_size, digest(path), flush=True)


def replay(path, name, jobs):
    print("Checking with", name, flush=True)
    if name == "nanoda":
        config = path.parent / "nanoda.json"
        config.write_text(json.dumps(dict(
            export_file_path=str(path), permitted_axioms=AXIOMS,
            unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
            pp_declars=["Singmaster.solutions", TARGET], pp_to_stdout=True, print_success_message=True)))
        lake("env", "nanoda_bin", str(config))
    elif name.startswith("con-"):
        lake("env", name, "--verified", f"--jobs={jobs}", str(path))
    else:
        lake("env", name, "--import" if name == "lean4lean" else "--from-export", str(path))
    print(name, "accepted the solution.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--source-only", action="store_true")
    mode.add_argument("--catalogue", action="store_true",
                      help="Compare at the exact upstream path and run the negative controls.")
    mode.add_argument("--replay", action="store_true",
                      help="Also check the combined export in Lean and Nanoda.")
    mode.add_argument("--full", action="store_true",
                      help="Also compare exports and replay with six checkers.")
    parser.add_argument("--jobs", type=int, default=4, help="Number of workers per Con checker.")
    args = parser.parse_args()
    original = check_source()
    if args.source_only:
        return
    build(original)
    if args.catalogue or args.full:
        lake("env", "python3", "-u", "Checks/Exact.py", "--controls")
    if not (args.replay or args.full):
        return
    with tempfile.TemporaryDirectory() as folder:
        if args.full:
            challenge = Path(folder) / "Official.ndjson"
            solution = Path(folder) / "Proof.ndjson"
            export(solution, "Main", PRIMITIVES)
            lake("build", REFERENCE)
            export(challenge, REFERENCE, PRIMITIVES)
            lake("env", "lean", "--run", "Checks/Compare.lean", str(challenge), str(solution))
        result = Path(folder) / "Conjecture.ndjson"
        export(result, "Conjecture", TARGETS)
        for name in (CHECKERS if args.full else ["leanchecker", "nanoda"]):
            replay(result, name, args.jobs)


if __name__ == "__main__":
    main()
