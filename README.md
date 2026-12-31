# Singmaster's conjecture

Sebastien Kawada

We prove [Singmaster's conjecture](Singmaster.lean#L42-L52) in Lean. The number of times an integer greater than one occurs in Pascal's triangle is bounded by an absolute constant. In fact, every sufficiently large integer occurs [at most eight times](Extensions/Results/SparseTail.lean#L41-L43).

The smallest integer to occur exactly eight times is [3003](Extensions/Range.lean#L24-L28).

$$
3003=\binom{3003}{1}=\binom{78}{2}=\binom{15}{5}=\binom{14}{6}.
$$

The other four occurrences follow from the symmetry $\binom{n}{k}=\binom{n}{n-k}$.

The [Zenodo archive](https://doi.org/10.5281/zenodo.25804372) contains a two-page outline of the proof and the source code for [version 1.0.0](https://github.com/chreia/singmaster/releases/tag/v1.0.0). The [verification guide](VERIFICATION.md) explains how to check the proofs.

## The theorem in Lean

For an integer $t>1$, let $N(t)$ count the pairs $(n,k)$ with $1\le k < n$ and $\binom{n}{k}=t$. The proof gives the [explicit bound](Schedule/Single.lean#L15-L22)

$$
N(t)\le 2^{10^{98}} \qquad (t>1).
$$

The following statement is exactly the one in [Google DeepMind's Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Wikipedia/Singmaster.lean#L41-L51).

```lean
theorem singmaster: ∃ (C : ℕ), ∀ (t : ℕ), t > 1 →
    (Singmaster.solutions t).Finite ∧ (Singmaster.solutions t).ncard ≤ C := by
  exact ⟨Numerals.bound, fun t _ => ⟨solutions_finite t, Numerals.bound_all t⟩⟩
```

The [source](Singmaster.lean#L42-L52) preserves the original definition of `Singmaster.solutions` and the catalogue attributes. The [verification scripts](VERIFICATION.md#what-is-compared) compare the statement and its dependencies with the catalogue. Six proof checkers accepted the exported proof. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Selected theorems

| Result | Lean source |
| --- | --- |
| Uniform boundedness | [`singmaster`](Singmaster.lean#L50-L52) |
| Explicit bound | [`Numerals.bound_eq`](Schedule/Single.lean#L22) and [`Numerals.bound_all`](Schedule/Single.lean#L50) |
| At most eight occurrences for all sufficiently large integers | [`eventual_eight`](Extensions/Results/SparseTail.lean#L41-L43) |
| The first integer to occur eight times | [`eight_at_3003` and `first_eight_at_3003`](Extensions/Range.lean#L24-L28) |
| Only finitely many integers occur seven times | [`finite_seven`](Extensions/Range.lean#L38) |
| Fibonacci classification of interior repetitions | [`interior_collisions`](Extensions/Interior.lean#L30-L35) |
| Criterion for eight occurrences beyond a threshold | [`eventual_eight_iff`](Extensions/Interior.lean#L48-L51) |
| Growth of the Fibonacci family | [`FibFamily.value_asymptotic`](Extensions/Pascal/FibAsymptotic/Second.lean#L104) |
| Frequency of integers occurring four times | [`four_next_limit`](Extensions/Conjecture.lean#L35) |
| Spacing of integers occurring eight times | [`eight_spacing_refined`](Extensions/Conjecture.lean#L63) |

The [guide to the extensions](Extensions/README.md) describes the Fibonacci family and gives the precise hypotheses of the classification theorems.

## How the uniform bound is proved

By symmetry it suffices to count occurrences in the left half of the triangle, where $k\le n/2$. Fix a sufficiently large integer $B\ge 5$, independent of $t$. Each of the columns $1\le k < B$ contains the given value at most once.

For $n\le k^2$, a [determinant estimate](Pascal/Cubic/Cluster.lean) bounds the number of occurrences in a short interval. A [covering argument](Pascal/Fractions/Square.lean) then gives a [bound for the whole range](Pascal/Cubic/Square.lean). For $k^2 < n\le k^B$, the proof combines a [gap estimate](Pascal/Numeric/Main.lean) with a [subdivision of this range](Schedule/TowerInterior.lean).

The remaining occurrences have $k\ge B$ and $n>k^B$. If there are any, choose one $(n_0,k_0)$ with the largest column index $k_0$. The key [arithmetic estimate](Assembly/Comparison.lean) gives a [relation between the rows](Schedule/Effective.lean#L117-L130). For each such occurrence $(n,k)$ there are integers $1\le a,b\le B$ such that

$$
|an-bn_0|\le Bk_0.
$$

With $(n_0,k_0)$ fixed, each choice of $(a,b)$ confines $n$ to an interval of length at most $2Bk_0\le 2k_0^2$. Since the row index decreases as the column index increases, every such row is at least $n_0>k_0^B\ge k_0^5$. The [gap between any two such rows](Pascal/Gap.lean#L70-L74) exceeds $2k_0^2$. Thus [each pair $(a,b)$ accounts for at most one occurrence](Pascal/Lines.lean#L59-L71). There are at most $B^2$ such pairs, independently of $t$.

The [final count](Schedule/Count.lean) and the [choice of constants](Schedule/Single.lean) give the explicit bound above.

## Build and verify

Use Git, Python 3.11 or later and the pinned Lean toolchain. To check the uniform bound, run the following commands from the repository root.

```sh
python3 verify.py --source-only
lake exe cache get
python3 verify.py --full
```

To compile just the theorem, run `lake build Singmaster`. For a shorter check, `python3 verify.py` builds the theorem and checks its statement, the explicit bound, the axioms and six formulations of the counting problem.

The extensions form a separate Lake project. To check the eventual bound of eight and the other results, run the same commands in [Extensions](Extensions/).

```sh
cd Extensions
python3 verify.py --source-only
lake exe cache get
python3 verify.py --full
```

## Relation to the paper

The two Lean projects give separate proofs of uniform boundedness. They share the arithmetic tensor inequality and use different auxiliary polynomials. The root project gives the smaller explicit constant. The second project also proves the eventual bound of eight and the classification results listed above.

The paper also proves an inverse theorem for the greatest common divisor of two binomial coefficients, estimates the height of their quotient and shows that the number of integers up to $X$ occurring at least five times has order $\log\log X$. The [verification guide](VERIFICATION.md#relation-to-the-paper) describes the precise scope of the formalization.

The [finite calculation for equal displacements](Computations/diagonal.py) and the [check of the collision diagram](Computations/collisions.py) use only the Python standard library.

```sh
python3 Computations/diagonal.py
python3 Computations/collisions.py
```

## Sources

* The [catalogue source](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Wikipedia/Singmaster.lean) has SHA-256 `7b4f824ed769628a423faa9c61c103d294deb25bec112def720934da0382b13f`.
* The interior proof develops the carry argument of [Matomäki, Radziwiłł, Shao, Tao and Teräväinen](https://arxiv.org/abs/2106.03335). It uses parts of [Mohammad Razeghi's formalization](https://github.com/razeghi71/SingmasterBounds/tree/62adf896724378eb192ee15129cea06816ad1119) for exponential sums, with credit in the adapted files. See [Solution-LICENSE](Solution-LICENSE). The catalogue files retain their [original license](LICENSE).
* The rational tensor comparison uses the flat arithmetic certificate from [project 14 of the readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src). The required sources are in [P](P) and [Q](Q). See [Tensor-NOTICE](Tensor-NOTICE), [Tensor-LICENSE](Tensor-LICENSE) and [Tensor-COMPATIBILITY.txt](Tensor-COMPATIBILITY.txt). Lean checks the certificate as part of the proof.
