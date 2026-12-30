module

public import Pascal.Examples.Pairs
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Linarith

/-!
# Six occurrences in a Fibonacci family

D. A. Lind, *The quadratic field ℚ(√5) and a certain Diophantine equation*,
Fibonacci Quarterly 6 (1968), §5, gives a Fibonacci parametrization
of the adjacent-row equality.
<https://www.fq.math.ca/Scanned/6-3/lind.pdf>

D. Singmaster, *Repeated binomial coefficients and Fibonacci numbers*,
Fibonacci Quarterly 13 (1975), equations (1) and (6) and §3, gives
the parametrization used here and the consequence for multiplicities.
<https://www.fq.math.ca/Scanned/13-4/singmaster.pdf>

We verify the family directly using the even case of Cassini's identity.
Starting at index one puts both positions strictly left of the center.
-/

@[expose] public section

namespace Singmaster

namespace FibFamily

open Nat (fib)

/-- The larger row of the adjacent pair. -/
def row (i : ℕ) : ℕ := fib (2*i+2) * fib (2*i+3)

/-- The smaller of the two column indices. -/
def column (i : ℕ) : ℕ := fib (2*i) * fib (2*i+3)

/-- The common entry in the two rows. -/
def value (i : ℕ) : ℕ := (row i).choose (column i)

/-- Cassini's identity at an even index, with no integer subtraction. -/
theorem cassini (i : ℕ) :
    fib (2*i+1)^2 = fib (2*i) * (fib (2*i) + fib (2*i+1)) + 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.mul_succ, show 2*i+2+1 = 2*i+1+2 by omega,
        Nat.fib_add_two, Nat.fib_add_two (n := 2*i)]
    nlinarith

private theorem quadratic (i : ℕ) :
    row i * (column i + 1) + (row i - column i) = (row i - column i)^2 := by
  have hgap : row i - column i = fib (2*i+1) * fib (2*i+3) := by
    unfold row column
    rw [Nat.fib_add_two (n := 2*i), Nat.add_mul, Nat.add_sub_cancel_left]
  rw [hgap, mul_pow, cassini]
  unfold row column
  rw [Nat.fib_add_two (n := 2*i+1), Nat.fib_add_two (n := 2*i)]
  ring

private theorem adjacent (n k : ℕ) (h : k < n)
    (he : n * (k+1) + (n-k) = (n-k)^2) :
    n.choose k = (n-1).choose (k+1) := by
  have h₁ : (n-1).choose k * n = n.choose k * (n-k) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using Nat.choose_mul_succ_eq (n-1) k
  have h₂ : n * (k+1) = (n-k) * (n-1-k) := by
    rw [show n-1-k = n-k-1 by omega, Nat.mul_sub, Nat.mul_one, ← sq, ← he,
        Nat.add_sub_cancel]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (n-k)*(k+1) by
    exact Nat.mul_pos (Nat.sub_pos_of_lt h) (Nat.succ_pos _))
  rw [← mul_assoc, ← h₁, mul_assoc, h₂, mul_comm (n-k), ← mul_assoc,
      ← Nat.choose_succ_right_eq, mul_assoc, mul_comm (k+1)]

/-- Both columns stay strictly on the left, including after the shift. -/
theorem range {i : ℕ} (hi : 0 < i) :
    i ≤ row i ∧ 5 ≤ column i ∧ 2 * column i + 5 ≤ row i := by
  have h := Nat.le_fib_self (n := 2*i+3) (by omega)
  have ha : 1 ≤ fib (2*i) := Nat.fib_pos.mpr (by omega)
  have hb := Nat.fib_lt_fib_succ (n := 2*i) (by omega)
  unfold row column
  rw [Nat.fib_add_two (n := 2*i)]
  have h₁ := Nat.mul_le_mul_right (fib (2*i+3)) ha
  have h₂ := Nat.mul_le_mul_right (fib (2*i+3)) hb
  rw [Nat.succ_mul] at h₂
  rw [Nat.one_mul] at h₁
  rw [Nat.add_mul]
  omega

/-- The adjacent-row equality generating the two nontrivial pairs. -/
theorem identity {i : ℕ} (hi : 0 < i) :
    (row i).choose (column i) = (row i - 1).choose (column i + 1) := by
  have h := (range hi).2.2
  exact adjacent _ _ (by omega) (quadratic i)

/-- The row lower bound makes the sixfold values unbounded. -/
theorem multiplicity {i : ℕ} (hi : 0 < i) :
    row i ≤ value i ∧ 6 ≤ (countedPairs (value i)).ncard := by
  obtain ⟨_, hk, hn⟩ := range hi
  constructor
  · exact Left.row_le (m := column i) ⟨⟨by omega, by omega, rfl⟩, by omega⟩
  · exact Positions.of_two (k := column i) (n := row i) (by omega)
      (Nat.lt_succ_self _) (by omega) (show 2*(column i+1) < row i-1 by omega)
      rfl (identity hi).symm

end FibFamily

/-- Arbitrarily large integers occur in at least six positions. -/
theorem frequently_six : ∀ B : ℕ, ∃ t : ℕ, B ≤ t ∧ 6 ≤ (countedPairs t).ncard := by
  intro B
  obtain ⟨hrow, hsix⟩ := FibFamily.multiplicity (Nat.succ_pos B)
  exact ⟨FibFamily.value (B+1),
    (Nat.le_succ B).trans ((FibFamily.range (Nat.succ_pos B)).1.trans hrow), hsix⟩

/-- The set of entries of multiplicity at least six is infinite. -/
theorem infinite_six : Set.Infinite {t : ℕ | 6 ≤ (countedPairs t).ncard} := by
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  obtain ⟨t, ht, h6⟩ := frequently_six (b+1)
  exact ⟨t, h6, ht⟩

end Singmaster

