# Singmaster's conjecture

Sebastien Kawada

We prove in Lean that the number of occurrences of an integer $t>1$ in Pascal's triangle is bounded by an absolute constant. The [proof](Singmaster.lean#L42-L52) gives the explicit bound $2^{10^{98}}$. A [second development](Extensions/Range.lean) proves that every sufficiently large integer occurs at most eight times. The [verification guide](VERIFICATION.md) explains how to check both results.

An occurrence is a pair $(n,k)$ with $1\le k<n$ and $\binom{n}{k}=t$. Reflection counts twice unless $n=2k$. For instance, $3003$ occurs eight times. It is the first integer greater than one to do so.

$$
3003=\binom{3003}{1}=\binom{78}{2}=\binom{15}{5}=\binom{14}{6}.
$$

## The theorem

The declaration below proves the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Wikipedia/Singmaster.lean). The definition of `Singmaster.solutions`, the theorem type and the catalogue attributes are unchanged. Only the proof and one import differ.

```lean
@[category research open, AMS 11]
theorem singmaster: ∃ (C : ℕ), ∀ (t : ℕ), t > 1 →
    (Singmaster.solutions t).Finite ∧ (Singmaster.solutions t).ncard ≤ C := by
  exact ⟨Numerals.bound, fun t _ => ⟨solutions_finite t, Numerals.bound_all t⟩⟩
```

[`Numerals.bound_all`](Schedule/Single.lean) supplies the bound. The [axiom check](Checks/Exact.lean) finds only `propext`, `Classical.choice` and `Quot.sound`. The counting set and the numerical witness use no axioms.

## Build and check

Use the pinned Lean toolchain, Git and Python 3.11 or newer. From the repository root run

```sh
python3 verify.py --source-only
lake exe cache get
python3 verify.py --full
```

To compile just the theorem, use `lake build Singmaster`. For a shorter verification, `python3 verify.py` builds the theorem and checks its type, its witness, the axioms and six formulations of the counting problem. The [verification guide](VERIFICATION.md) describes the comparison with the catalogue and the six proof replays.

The extensions form a separate Lake project. They use additional results on integral points and short tangent vectors. The commands above build the uniform proof without those dependencies. To check the extensions, start at the repository root and run

```sh
cd Extensions
python3 verify.py --source-only
lake exe cache get
python3 verify.py --full
```

## Where to start

| Result | Source |
| --- | --- |
| Uniform boundedness | [`Singmaster.singmaster`](Singmaster.lean#L42-L52) |
| Explicit constant | [`Singmaster.Numerals.bound_eq` and `bound_all`](Schedule/Single.lean) |
| Eventual bound of eight | [`Singmaster.eventual_eight`](Extensions/Results/SparseTail.lean) |
| First eightfold value and eventual exclusion of seven | [`Singmaster.first_eight_at_3003` and `finite_seven`](Extensions/Range.lean) |
| Fibonacci classification and criterion for eight occurrences | [`Singmaster.interior_collisions` and `eventual_eight_iff`](Extensions/Interior.lean) |
| Asymptotics of the Fibonacci values | [`Singmaster.FibFamily.value_asymptotic`](Extensions/Pascal/FibAsymptotic/Second.lean) |
| Frequencies and spacing | [`Singmaster.four_next_limit` and `eight_spacing_refined`](Extensions/Conjecture.lean) |

The [guide to the extensions](Extensions/README.md) states the quantifiers and the ranges of the classification results. In particular the upper bound of eight is eventual. Whether any integer greater than one occurs more than eight times remains undecided here.

## The paper and the formal proofs

Both parts of Theorem A are formalized. Each project builds separately and proves uniform boundedness. They share the arithmetic tensor comparison and use different auxiliary polynomials and numerical estimates. The [guide to the formal statements](VERIFICATION.md) explains the comparison with the paper. The overlap theorem and the sharp estimate for the number of integers of multiplicity at least five are proved in the text.

The [finite calculation for equal displacements](Computations/diagonal.py) and the [check of the collision diagram](Computations/collisions.py) use only the Python standard library. Run them from the root with

```sh
python3 Computations/diagonal.py
python3 Computations/collisions.py
```

## The uniform proof

By symmetry it suffices to count positions with $k\le n/2$. In the range $n\le k^2$, a [local determinant](Pascal/Cubic/Cluster.lean) bounds the number of points in a short interval. A [covering argument](Pascal/Fractions/Square.lean) yields the [bound for this range](Pascal/Cubic/Square.lean).

Farther from the middle, the [interior gap estimate](Pascal/Numeric/Main.lean) controls the separation of equal entries for $n\le k^B$ once the column exceeds an explicit threshold. The [subdivision of the intermediate range](Schedule/TowerInterior.lean) handles smaller columns. When $n>k^B$, we count $k<B$ separately and apply an [arithmetic tensor inequality](Assembly/Comparison.lean) for $k\ge B$. Its application uses a polynomial [linear in the two upper Witt coordinates](Pascal/Contact/Main.lean), an [elimination argument](Pascal/Elimination/Reduction.lean) and a [representative nonzero at the required points](Pascal/Affine/Representative.lean). The [count](Schedule/Count.lean) and [numerical estimates](Schedule/Single.lean) put the ranges together.

## Sources

* The [catalogue source](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Wikipedia/Singmaster.lean) has SHA-256 `7b4f824ed769628a423faa9c61c103d294deb25bec112def720934da0382b13f`.
* The interior proof develops the carry argument of [Matomäki, Radziwiłł, Shao, Tao and Teräväinen](https://arxiv.org/abs/2106.03335). It uses parts of [Mohammad Razeghi's formalization](https://github.com/razeghi71/SingmasterBounds/tree/62adf896724378eb192ee15129cea06816ad1119) for exponential sums, with credit in the adapted files. See [Solution-LICENSE](Solution-LICENSE). The catalogue files retain their [original license](LICENSE).
* The rational tensor comparison uses the flat arithmetic certificate from [project 14 of the readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src). The required sources are in [P](P) and [Q](Q). See [Tensor-NOTICE](Tensor-NOTICE), [Tensor-LICENSE](Tensor-LICENSE) and [Tensor-COMPATIBILITY.txt](Tensor-COMPATIBILITY.txt). The build checks the certificate itself. The tensor inequality is proved from the included sources.
