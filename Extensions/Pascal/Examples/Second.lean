module

public import Pascal.Examples.Fibonacci

/-!
# The second positive Fibonacci example has exactly six positions

The value at rows 104 and 103 is discussed by D. Singmaster, *Repeated
binomial coefficients and Fibonacci numbers*, Fibonacci Quarterly 13
(1975), §§2 and 4. The proof below uses one row per possible column
to certify the absence of other positions in the left half.
<https://www.fq.math.ca/Scanned/13-4/singmaster.pdf>
-/

@[expose] public section

namespace Singmaster
namespace FibFamily

private def second : ℕ := 61218182743304701891431482520

private def binom (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- For each relevant column k ≥ 2 the table gives the last row in
which column k does not exceed the target. -/
private def cut (k : ℕ) : ℕ :=
  [0,0,349909081743543,7161608258,34815524,1490091,187949,43788,14933,6554,
   3429,2037,1330,934,694,540,435,362,308,268,237,213,194,179,166,156,147,140,
   134,129,124,120,117,114,112,109,108,106,105,104,103,102,101,100,100,99,99,
   99,99,99].getD k 0

private theorem checked :
    ∀ k : Fin 50, 2 ≤ k.val → k.val ≠ 39 → k.val ≠ 40 →
      binom (cut k.val) k.val < second ∧ second < binom (cut k.val + 1) k.val := by
  decide

/-- The explicit common value at (104,39) and (103,40). -/
theorem second_value : value 2 = 61218182743304701891431482520 := by
  unfold value
  rw [show row 2 = 104 by decide, show column 2 = 39 by decide,
    Nat.choose_eq_descFactorial_div_factorial]
  decide

private theorem second_columns {n k : ℕ} (h : Left second n k) :
    k ∈ ({1,39,40} : Finset ℕ) := by
  have h₅₀ : k < 50 := by
    apply Positions.column_lt h
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  have hp := h.1.1
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra! hskip
  have hcut := checked ⟨k,h₅₀⟩ (by change 2 ≤ k; omega) hskip.2.1 hskip.2.2
  have he : binom (cut k) k < second ∧ second < binom (cut k + 1) k := hcut
  unfold binom at he
  rw [← Nat.choose_eq_descFactorial_div_factorial, ← Nat.choose_eq_descFactorial_div_factorial] at he
  rcases le_or_gt n (cut k) with hle | hgt
  · exact he.1.not_ge (h.1.2.2.ge.trans (Nat.choose_le_choose k hle))
  · exact he.2.not_ge ((Nat.choose_le_choose k hgt).trans_eq h.1.2.2)

/-- The second positive parameter gives exactly six occurrences. -/
theorem second_six : (countedPairs (value 2)).ncard = 6 := by
  refine Nat.le_antisymm ?_ (multiplicity (by decide : 0 < 2)).2
  rw [second_value]
  exact (Positions.of_columns (t := second) {1,39,40} second_columns).trans (by decide)

end FibFamily

end Singmaster

