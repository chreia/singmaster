# Verifying Singmaster's conjecture in Lean

The two projects can be checked independently. Each contains its own `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `SHA256SUMS` and `verify.py`. Run the commands below at the repository root for the uniform bound, or in [Extensions](Extensions/) for the classification and counting results. The two proofs use different auxiliary polynomials. Keep the Lake environments separate.

## Reproduce the checks

Use Git, the pinned Lean 4.36.0 toolchain and Python 3.11 or later. The first build needs network access to the public dependencies in the manifest. The exported proof terms need about 1.1 GB of temporary space in the first project and 3.5 GB in the second, in addition to the space for Lean and the library builds.

```sh
python3 verify.py --source-only
lake exe cache get
python3 verify.py --full
```

The full check builds the project, runs the tests below and replays the exports. For a more limited check choose one of the following commands.

| Command | Scope |
| --- | --- |
| `python3 verify.py --source-only` | Verifies the recorded file digests and reconstructs the pinned catalogue source. This step needs only Python. |
| `python3 verify.py` | Builds the project, checks the occurrence tests, the explicit bound and the axiom reports. The extensions also check all 45 further statements. |
| `python3 verify.py --catalogue` | Adds a comparison with the official module and three negative controls. |
| `python3 verify.py --replay` | Builds and checks the declarations, then replays the proof export in the Lean kernel and Nanoda. |
| `python3 verify.py --full` | Includes the catalogue comparison, the negative controls, the comparison of the two exports and all six replays. |

The `--jobs` option controls the number of workers for each of Con-Leche and Con-Ron. It defaults to four. The scripts use the executables in the Lean toolchain and Python's standard library.

## What is compared

The reference is [Google DeepMind's Singmaster.lean](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Wikipedia/Singmaster.lean). Its SHA-256 digest is `7b4f824ed769628a423faa9c61c103d294deb25bec112def720934da0382b13f`.

1. [Exact.py](Checks/Exact.py) compiles the reference and the proved file separately at `FormalConjectures.Wikipedia.Singmaster`. The proof is built as [Singmaster.lean](Singmaster.lean) in the root project and [Main.lean](Extensions/Main.lean) in the second. In both cases the check also compares the resulting declaration with the one compiled at the catalogue path. The root project includes the [reference text](Checks/Upstream/Singmaster.lean.txt). The second project reads it from the pinned dependency.
2. [Exact.lean](Checks/Exact.lean) compares the elaborated theorem type and the declarations on which that type depends. This includes the body of `Singmaster.solutions`. The reference theorem itself is absent from the proof's imports. The three negative controls change the threshold, exclude the first column or replace the proof by a placeholder. All three must be rejected.
3. [Occurrences.lean](Checks/Occurrences.lean) tests the conclusion in six forms. They include an arbitrary finite list of distinct positions and an array given only by Pascal's recurrence and boundary values.
4. [Compare.lean](Checks/Compare.lean) runs `Lake.Check.compareAt` and `Lake.Check.checkAxioms` directly on separate exports of the challenge and the proof. These are local comparisons without a sandbox. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Neither `sorryAx` nor native evaluation axioms are permitted.
5. The six replays use `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron`. The root export contains the catalogue theorem and its dependencies together with primitive declarations used for comparison. The second project replays a joint export of the 46 declarations in [`TARGETS`](Extensions/verify.py).

## Reading the output

The comparison reports 5,263 matching declarations in the statement. The proof in the root project uses 81,569 declarations. The numerical witness and the solution set have empty axiom lists. For the main theorem the output should include

```text
'Singmaster.singmaster' depends on axioms: [propext, Classical.choice, Quot.sound]
```

During the catalogue comparison, the original tag `research open` and the extra proof import trigger style warnings. The included arithmetic libraries also produce linter warnings. A report of `sorryAx` is expected only in the deliberately rejected control. The reference file contains the catalogue's original placeholder.

The formal results and their precise ranges are listed in the [main theorem guide](README.md) and the [extension guide](Extensions/README.md).

## Relation to the paper

The root project gives the bound $2^{10^{98}}$ in Theorem A. Its proof combines [a count near the middle](Pascal/Cubic/Square.lean) with [estimates up to a fixed power of the column](Schedule/TowerInterior.lean) and [a bound for the remaining large columns](Schedule/Count.lean). The [second project](Extensions/) proves the eventual bound of eight and the exclusion of seven. It gives a separate uniform estimate with the larger constant $2^{10^{250}}$.

The proof of the classification in Lean covers every fixed power range $n\le k^C$ and the varying range in [`variable_power_collisions`](Extensions/Interior.lean). The paper also treats a larger range. The formal counting results include the expansion for values of multiplicity four, a lower bound for multiplicity at least six and an upper bound for multiplicity eight. The order of growth for multiplicity at least five, the overlap theorem and the height estimates are proved in the paper.

## Proof exports

These SHA-256 digests identify the exports used in the verification of the two projects. The scripts create them in a temporary directory and print their sizes and digests.

| Project | Export | SHA-256 |
| --- | --- | --- |
| Uniform bound | `Proof.ndjson` | `979528e2824fcbd67c89aed82d71e352cd9360c8142dd64199ede4da69e20afb` |
| Uniform bound | `Official.ndjson` | `01607c59f1b0f750b2e386c47ade8088569c342b9769662c8964c1f42fb3d066` |
| Extensions | `Proof.ndjson` | `4fab48bd71cfd4272561808944408076121b159fd36f85f8f70843a091cfb89f` |
| Extensions | `Official.ndjson` | `01607c59f1b0f750b2e386c47ade8088569c342b9769662c8964c1f42fb3d066` |
| Extensions | `Conjecture.ndjson` | `d22019b179a4b564c373968abdb5ba4bd7542fbedbcca6663909d0aa4136f8b8` |

In each project `Lake.Check.compareAt` and `Lake.Check.checkAxioms` accepted the proof of `Singmaster.singmaster`. All three negative controls were rejected. A successful full run ends with six acceptance reports for the uniform proof export in the first project and six for the joint export in the second.

## Finite calculations

[`diagonal.py`](Computations/diagonal.py) implements the two searches in Appendix B. The proof there reduces the question of equal displacements $c\ge 2$ to a finite set of candidates with $X=n+c\le 4\,000\,000$. The program first checks the adjacent identity $\binom{14}{6}=\binom{15}{5}$ as a positive control. It then checks 74 pairs with $c$ fixed and 53,115 pairs with $d=m-c$ fixed. Neither search finds a solution. All comparisons use integers.

[`collisions.py`](Computations/collisions.py) enumerates $2\le k\le n/2$ through row 1,000. It finds nine repeated values at nineteen positions. It also compares the plotted points and contours with the [TikZ source](Computations/collisions.tex). The enumeration is exact. The contours use the real interpolation of the binomial coefficient by the gamma function.

```sh
python3 Computations/diagonal.py
python3 Computations/collisions.py
```
