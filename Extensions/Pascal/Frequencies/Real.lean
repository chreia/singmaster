module

public import Pascal.Frequencies.Expansion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A real expansion with an explicit error

The kth term is the kth root of k! X. The same error estimate applies
to any count between the exact multiplicity-four count and the total
number of nontrivial left positions.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Frequencies

open Finset

variable {D B k X r : ℕ}

def term (X k : ℕ) : ℝ := ((k.factorial : ℝ) * X) ^ (1 / (k:ℝ))

def series (X r : ℕ) : ℝ := ∑ k ∈ Icc 2 r, term X k

theorem term_nonneg (X k : ℕ) : 0 ≤ term X k :=
  Real.rpow_nonneg (by positivity) _

theorem term_power (hk : 0 < k) (X : ℕ) :
    (term X k)^k = (k.factorial : ℝ)*X := by
  rw [term,one_div,Real.rpow_inv_natCast_pow (by positivity) hk.ne']

theorem root_le_term (hk : 0 < k) (X : ℕ) : (root X k : ℝ) ≤ term X k := by
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (term_nonneg X k) hk.ne',term_power hk]
  have h : (root X k)^k ≤ k.factorial * X := Nat.pow_nthRoot_le (.inl hk.ne')
  exact_mod_cast h

theorem term_le_root (hk : 0 < k) (X : ℕ) : term X k ≤ (root X k : ℝ) + 1 := by
  rw [← pow_le_pow_iff_left₀ (term_nonneg X k) (by positivity) hk.ne',term_power hk]
  have h : k.factorial * X ≤ (root X k + 1)^k :=
    (Nat.lt_pow_nthRoot_add_one hk.ne' _).le
  exact_mod_cast h

theorem roots_le_series (X r : ℕ) : (roots X r : ℝ) ≤ series X r := by
  rw [roots,Nat.cast_sum]
  apply sum_le_sum
  intro k hk
  exact root_le_term (by have := (mem_Icc.mp hk).1; omega) X

theorem series_le_roots (X r : ℕ) : series X r ≤ (roots X r : ℝ) + r := by
  have ht : series X r ≤ ∑ k ∈ Icc 2 r, ((root X k : ℝ) + 1) :=
    sum_le_sum fun k hk => term_le_root (by have := (mem_Icc.mp hk).1; omega) X
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at ht
  rw [roots, Nat.cast_sum]
  exact ht.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))

def allowance (D B r X : ℕ) : ℝ :=
  (1 + 2*(B:ℝ)) * Nat.log2 X + 2 * (Nat.log2 X : ℝ)^(D+1) + ((r:ℝ)*r + r)

theorem allowance_nonneg (D B r X : ℕ) : 0 ≤ allowance D B r X := by
  unfold allowance
  positivity

theorem SparseAt.real_lower (h : SparseAt D B) (X r : ℕ) :
    series X r ≤ (exactly 4 X : ℝ) + allowance D B r X := by
  have hx := (h.root_bounds X r).1
  have hb := budget_le D B X
  have he : roots X r + r ≤ exactly 4 X + ((1+2*B)*Nat.log2 X +
      2*(Nat.log2 X)^(D+1) + (r*r + r)) := by omega
  apply (series_le_roots X r).trans
  unfold allowance
  exact_mod_cast he

theorem real_upper (X r : ℕ) :
    (total X : ℝ) ≤ series X r + Nat.log2 X * term X (r+1) := by
  have hb : total X ≤ roots X r + Nat.log2 X * root X (r+1) :=
    (total_le_columns X r).trans (Nat.add_le_add (columns_le_roots X r)
      (Nat.mul_le_mul (Nat.sub_le _ _) (column_le (Nat.succ_pos _) X)))
  refine le_trans (Nat.cast_le.mpr hb) ?_
  rw [Nat.cast_add,Nat.cast_mul]
  exact add_le_add (roots_le_series X r)
    (mul_le_mul_of_nonneg_left (root_le_term (Nat.succ_pos _) X) (Nat.cast_nonneg _))

theorem SparseAt.real_error (h : SparseAt D B) (X r : ℕ) {n : ℕ}
    (hl : exactly 4 X ≤ n) (hu : n ≤ total X) :
    |(n:ℝ) - series X r| ≤ allowance D B r X + (Nat.log2 X:ℝ) * term X (r+1) := by
  have h₁ := (h.real_lower X r).trans
    (add_le_add (Nat.cast_le.mpr hl) (le_refl (allowance D B r X)))
  have h₂ := (Nat.cast_le.mpr hu).trans (real_upper X r)
  have h₃ := allowance_nonneg D B r X
  have h₄ := mul_nonneg (Nat.cast_nonneg (Nat.log2 X) : (0:ℝ) ≤ _) (term_nonneg X (r+1))
  exact abs_le.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩

end Singmaster.Frequencies
