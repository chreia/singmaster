module

public import Pascal.Basic

@[expose] public section

namespace Singmaster

/-- A weak consequence of the interior theorem of Matomäki, Radziwiłł, Shao, Tao
and Teräväinen, restricted to a fixed power of the lower index. -/
def InteriorBound : Prop :=
  ∀ D : ℕ, ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ((leftPairs t).filter fun p => p.1 ≤ p.2 ^ D).card ≤ 2

/-- For a fixed pair of coefficients, the first row is in a short interval. -/
def NearLine (C M n N : ℕ) (v : ℕ × ℕ) : Prop :=
  0 < v.1 ∧ v.1 ≤ C ∧ 0 < v.2 ∧ v.2 ≤ C ∧
  v.1 * n ≤ v.2 * N + C * M ∧ v.2 * N ≤ v.1 * n + C * M

/-- Only pairs of binomial coefficients with the same value enter this hypothesis. -/
def SparseLines : Prop :=
  ∃ C : ℕ, 5 ≤ C ∧ ∀ {t n N k m : ℕ}, Left t n k → Left t N m →
    C ≤ k → k < m → k ^ C < n → m ^ C < N → ∃ v, NearLine C m n N v

/-- An arithmetic input for finding the lines. The two products have a common
divisor that is large in comparison with their sizes and with the first row.
The rows are listed in descending order. -/
def AllocationLines : Prop :=
  ∃ C : ℕ, 5 ≤ C ∧ ∀ {t n N k m : ℕ}, C ≤ k → k < m → N ≤ n →
    k ^ C < n → m ^ C < N → t ∣ n.descFactorial k → t ∣ N.descFactorial m →
    n ^ 4 * max (n ^ k) (N ^ m) ≤ t ^ 4 → ∃ v, NearLine C m n N v

end Singmaster

