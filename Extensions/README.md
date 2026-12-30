# Multiplicities and repetitions in Pascal's triangle

This Lean project proves [the eventual bound of eight](Results/SparseTail.lean) and classifies [interior repetitions](Interior.lean). It also proves estimates for the frequencies and spacing of repeated values. The [uniform proof in the parent directory](../README.md) has a smaller explicit constant and fewer dependencies.

Write $N(t)$ for the number of pairs $(n,k)$ with $1\le k<n$ and $\binom nk=t$. Reflected positions count separately when distinct. The results in [Conjecture.lean](Conjecture.lean), [Interior.lean](Interior.lean) and [Range.lean](Range.lean) give

$$
 N(t)\le 2^{10^{250}}\quad\text{for all }t,\qquad
 N(t)\in\{2,3,4,5,6,8\}\quad\text{for all sufficiently large }t .
$$

The first estimate is explicit. The proof of the second gives no numerical starting point. The example $3003$ occurs exactly eight times. Whether any integer greater than one occurs more than eight times and whether infinitely many attain eight remain open here.

## Classifying collisions

Use the left half $1\le M\le N/2$. Given two positions $(N,M)$ and $(n,m)$ of the same value with $M<m$, set $d=N-n+m-M$. For positive integers $i$ write

$$
 r_i=F_{2i+2}F_{2i+3},\qquad k_i=F_{2i}F_{2i+3},\qquad
 t_i=\binom{r_i}{k_i}=\binom{r_i-1}{k_i+1}.
$$

Here $F_0=0$ and $F_1=1$. The [family](Pascal/Examples/Fibonacci.lean) is classical. The following statements describe when it accounts for every pair of equal entries.

* `short_collisions` gives absolute positive integers $A,T$ such that if $t\ge T$ and $d^A<m$, the two positions are $(r_i,k_i)$ and $(r_i-1,k_i+1)$ for a unique $i$.
* `interior_collisions` gives the same classification under $N\le M^C$ for every fixed $C$ and every sufficiently large $t$ depending on $C$. The theorem `variable_power_collisions` gives absolute constants $A,T$ such that for $t\ge T$ the same conclusion holds whenever $N\le M^C$ and $M$ is at least the [spacing threshold](Pascal/Numeric/Subpower.lean) for $C,A$. Here $C$ may be any positive integer.
* `eventual_eight_iff` says that for all sufficiently large $t$, one has $N(t)=8$ exactly when $t=t_i$ and there is a further left-half position $(n,k)$ with $2\le k<k_i$. The index and extra position are unique by [the uniqueness theorem](Interior.lean). For each fixed $C$, the extra position satisfies $k^C<n$ beyond a threshold depending on $C$.
* `limsup_fibonacci` shows that $\limsup_i N(t_i)=\limsup_t N(t)$. The limit superior is eight if infinitely many indices admit an extra position, and six otherwise.
* `eight_spacing` gives $v>u^{\varphi^4}$ for any sufficiently large eightfold values $u<v$, where $\varphi=(1+\sqrt5)/2$. This exponent is best possible for the full sequence of adjacent repetitions. The proof does not require infinitely many eightfold values.

## Frequencies

Let $A_j(X)$ count values $2\le t\le X$ with $N(t)=j$ and $A_{\ge j}(X)$ those with $N(t)\ge j$. For each fixed integer $r\ge 1$, `four_next_limit` gives

$$
 \lim_{X\to\infty}
 \frac{A_4(X)-\sum_{k=2}^{r}(k! X)^{1/k}}{X^{1/(r+1)}}
 =((r+1)!)^{1/(r+1)}.
$$

In particular $A_4(X)\sim\sqrt{2X}$. Each term comes from a single column. Corrections from central entries and repeated values are small enough to preserve every coefficient. For an absolute integer $D$, `five_count` bounds $A_{\ge 5}(X)$ by $(L-1)_+L^D$, where $L=\lfloor\log_2 X\rfloor$ for $X\ge1$. See the [counting argument](Pascal/Frequencies/Main.lean).

The [Fibonacci asymptotic](Pascal/FibAsymptotic/Second.lean) is

$$
 t_i\sim \sqrt{\frac{5}{2\pi\varphi^4}}\,
 \frac{\exp(\varphi^{4i+4}\log(\varphi)/\sqrt5)}{\varphi^{2i}}.
$$

More precisely, for $b=(\varphi^4-1)/2$ the ratio $t_{i+1}/(t_i^{\varphi^4}(\log t_i)^b)$ tends to $K=(2\pi/(\sqrt5\log\varphi))^b/\varphi^2>1$. Thus `eight_spacing_refined` gives $v>a u^{\varphi^4}(\log u)^b$ for any fixed $a<K$ and sufficiently large eightfold values $u<v$.

It follows that the number of positive indices with $t_i\le X$ is asymptotic to $c\log\log X$, where $c=1/(4\log\varphi)$. For each $\epsilon>0$ and all sufficiently large $X$,
$$
 A_{\ge 6}(X)>(c-\epsilon)\log\log X,\qquad
 A_8(X)<(c+\epsilon)\log\log X.
$$
The limit $A_8(X)/\log\log X\to c\delta$ holds exactly when the positive indices with an extra position have natural density $\delta$. See `six_count_lower`, `eight_count_upper` and `eight_density_iff`.

## Further statements

| Lean name | Conclusion |
| --- | --- |
| `eventual_eight` | $N(t)\le 8$ for all sufficiently large $t$. |
| `eight_at_3003`, `first_eight_at_3003` | $3003$ occurs eight times. Every smaller integer occurs fewer times. |
| `occurrence_frequencies` | For $X\ge 2^{15\cdot 7^B}$, at least $B+4$ positive integers through $X$ occur at least six times. |
| `eventual_six_or_eight`, `finite_seven` | Eventually $N(t)\le 6$ or $N(t)=8$. Seven occurs only finitely often as a multiplicity. |
| `central_five` | Sufficiently large central binomial coefficients occur at most five times. |
| `multiplicity_limits` | $\liminf N(t)=2$ and $\limsup N(t)\in\{6,8\}$. |
| `bounded_displacements` | For any fixed $D$, all sufficiently large equal pairs on the left half with distinct columns and total row and column displacement at most $D$ are adjacent members of the classical Fibonacci construction. |
| `Directions.equal_bound_choose` | For equal displacements $2\le c\le m\le n$, the equality $\binom nm=\binom{n+c}{m-c}$ forces $n<6c^2$. |
| `Directions.line_exclusion` | For equal entries at left-half positions $(x+y,x)$ and $(x+y+a,x-b)$ with $a,b>0$, the inequality $\lvert py-qx\rvert\le C(a+b)$ for some integers $1\le p,q\le C$ implies $x\le (a+b)^{A(C)}$. |
| `fixed_falling_columns` | Falling factorials of two distinct fixed lengths at least two share only finitely many values. |

## Checking the results

Run these commands in `Extensions/` with Lean 4.36.0 and Python 3.11 or newer. The manifest specifies public repositories and exact revisions. Allow space for the Mathlib and Arithmetic builds and about 3.5 GB for the temporary exports during full replay.

```sh
python3 verify.py --source-only
lake exe cache get
lake build Main Conjecture
python3 verify.py --full
```

For details of the statement comparison, the axiom checks and the six proof replays, see the [verification guide](../VERIFICATION.md). The list of 46 declarations checked together is `TARGETS` in [verify.py](verify.py).

## Guide to the arguments

For the uniform bound, [the interior estimate](Pascal/Numeric/Main.lean) controls columns $k$ with $n\le k^B$. Each column $k<B$ contributes at most one position. For $k\ge B$ and $k^B<n$, the [arithmetic comparison](Assembly/Comparison.lean) confines pairs of rows to a bounded list of strips. The [line count](Pascal/Lines.lean) bounds the number of positions, since a fixed strip about a reference position cannot contain two other such rows.

The [numerical estimate](Schedule/TowerThree.lean) counts the [overlap](Schedule/TowerInterior.lean) between $k^5<n$ and $n\le k^B$. For columns below the threshold of the gap estimate, the rows in this range satisfy $n\le 2^K$ for an explicit $K$. The columns $k<K$ contribute at most $K$ positions. For $k\ge K$, the [subdivision](Schedule/TowerPartition.lean) into dyadic intervals and smaller cells gives at most $K^{10}$ positions.

[Uniqueness of the nontrivial sparse position](Results/SparseTail.lean) uses a second comparison for one fixed column and a varying column, and integral tangents for two fixed columns. Combined with at most two interior positions, the trivial column $k=1$ and reflection, it yields the eventual eight. [Central entries](Pascal/Numeric/Central.lean) admit a sharper count. The [Fibonacci family](Pascal/Examples/Fibonacci.lean) supplies the lower bound for the limit superior.

For bounded displacement, unequal shifts along an unbounded sequence give a limiting ratio with at least three conjugates. [Specializing](Pascal/Direction/Specialize.lean) at those conjugates yields [three places at infinity](Curves/Siegel.lean). Siegel's theorem rules out that sequence. The [equal shift argument](Pascal/Direction/Equal.lean) uses explicit products. The remaining adjacent equality has the [Fibonacci parametrization](Pascal/Examples/Adjacent.lean).

The [elimination argument](Pascal/Elimination/Compressed.lean) uses a single determinant to control the degrees. The [mean value estimate](Pascal/Vinogradov), [congruencing step](Pascal/Congruencing) and [Taylor argument](Pascal/Taylor) give a threshold of $2^{(10^6 C)^{21}}$ for the interior gap at exponent $C$. Consequently the [numerical calculation](Schedule/TowerOne.lean) takes $B=2^{2^{806}}$ and bounds the count by $B^{473}\le 2^{10^{250}}$. [Schedule/Single.lean](Schedule/Single.lean) supplies the width certificate and the remaining arithmetic inequalities.

[Displacement](Pascal/Displacement) puts the three short products obtained by cancellation on a common grid. The [contact argument](Pascal/Collapse) and [shifted pair](Pascal/MixedPair/Main.lean) provide one nonvanishing certificate on all targets. The [interpolation argument](Pascal/MixedDecoder/Available.lean) supplies an operator for each grid of auxiliary points. [The arithmetic comparison](Results/Interior.lean) shows that for large $d$ one must have $m\le d^A$. [Classification](Pascal/Classification/Main.lean) then relates the eightfold values to extra positions in the Fibonacci family.

## Sources

* The [catalogue source](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Wikipedia/Singmaster.lean) has SHA-256 `7b4f824ed769628a423faa9c61c103d294deb25bec112def720934da0382b13f`.
* The interior proof develops the carry argument of [Matomäki, Radziwiłł, Shao, Tao and Teräväinen](https://arxiv.org/abs/2106.03335). It uses parts of [Mohammad Razeghi's formalization](https://github.com/razeghi71/SingmasterBounds/tree/62adf896724378eb192ee15129cea06816ad1119) for exponential sums, with credit in the adapted files. See [LICENSE](LICENSE).
* The rational tensor comparison uses the flat arithmetic certificate from [project 14 of the readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src). The required sources are in [P](P) and [Q](Q). See [Tensor-NOTICE](Tensor-NOTICE), [Tensor-LICENSE](Tensor-LICENSE) and [Tensor-COMPATIBILITY.txt](Tensor-COMPATIBILITY.txt). The build checks the certificate itself. The comparison is proved from the included sources.
* The extensions use [short tangents](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/TangentVectors/Main.lean#L325) and [Siegel's theorem](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Siegel.lean) from the pinned Arithmetic package. Its sources supply both proofs.
* See [Lind](https://www.fq.math.ca/Scanned/6-3/lind.pdf) and [Singmaster](https://www.fq.math.ca/Scanned/13-4/singmaster.pdf) for the adjacent family.
