module

public import Pascal.Frequencies.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity

/-!
# Separating the size of successive columns

Every fixed power of the binary logarithm is smaller in order than
each positive power of X. In particular the total omitted tail after
column r is smaller in order than the contribution of column r.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Frequencies

open Filter Asymptotics

variable {a : ℝ} {r D B : ℕ}

theorem log2_power (d : ℕ) (ha : 0 < a) :
    (fun X : ℕ => (Nat.log2 X : ℝ)^d) =o[atTop] fun X => (X:ℝ)^a := by
  have ht := (isLittleO_log_rpow_rpow_atTop (d:ℝ) ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := ht.const_mul_left ((Real.log 2)⁻¹ ^ d)
  refine (isBigO_of_le _ ?_).trans_isLittleO hh
  intro X
  simp only [Function.comp_apply,Real.rpow_natCast,← mul_pow,← div_eq_inv_mul,Real.norm_eq_abs]
  exact abs_le_abs_of_nonneg (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.log2_le_logb X) d)

theorem log2_small (ha : 0 < a) :
    (fun X : ℕ => (Nat.log2 X : ℝ)) =o[atTop] fun X => (X:ℝ)^a := by
  simpa only [pow_one] using log2_power 1 ha

theorem allowance_small (D B r : ℕ) (ha : 0 < a) :
    allowance D B r =o[atTop] fun X => (X:ℝ)^a := by
  have h₁ := (log2_small ha).const_mul_left (1 + 2*(B:ℝ))
  have h₂ := (log2_power (D+1) ha).const_mul_left 2
  have h₃ := (log2_power 0 ha).const_mul_left ((r:ℝ)*r + r)
  simp only [pow_zero, mul_one] at h₃
  exact (h₁.add h₂).add h₃

theorem term_bigO (k : ℕ) :
    (fun X : ℕ => term X k) =O[atTop] fun X => (X:ℝ)^(1/(k:ℝ)) := by
  have hh := (isBigO_refl (fun X : ℕ => (X:ℝ)^(1/(k:ℝ))) atTop).const_mul_left
    ((k.factorial:ℝ)^(1/(k:ℝ)))
  exact hh.congr (fun _ => (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm)
    (fun _ => rfl)

theorem tail_small (hr : 0 < r) :
    (fun X : ℕ => (Nat.log2 X:ℝ) * term X (r+1)) =o[atTop]
      fun X => (X:ℝ)^(1/(r:ℝ)) := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have he : 1/((r+1:ℕ):ℝ) < 1/(r:ℝ) :=
    one_div_lt_one_div_of_lt hr' (Nat.cast_lt.mpr (Nat.lt_succ_self r))
  have hh := (log2_small (sub_pos.mpr he)).mul_isBigO (term_bigO (r+1))
  refine hh.congr (fun _ => rfl) (fun X => ?_)
  rw [← Real.rpow_add' (Nat.cast_nonneg _) (by rw [sub_add_cancel]; positivity),
    sub_add_cancel]

/-- A single expansion for all counts between the exact multiplicity-four
count and the number of nontrivial positions. -/
theorem SparseAt.expansion (h : SparseAt D B) (hr : 0 < r) {f : ℕ → ℕ}
    (hl : ∀ X, exactly 4 X ≤ f X) (hu : ∀ X, f X ≤ total X) :
    (fun X : ℕ => (f X:ℝ) - series X r) =o[atTop] fun X => (X:ℝ)^(1/(r:ℝ)) := by
  have ha : 0 < 1/(r:ℝ) := by positivity
  have hh := (allowance_small D B r ha).add (tail_small hr)
  refine (isBigO_of_le _ ?_).trans_isLittleO hh
  intro X
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (h.real_error X r (hl X) (hu X)).trans (le_abs_self _)

theorem subpower (hs : Affine.FullSparse) (ha : 0 < a) :
    (fun X : ℕ => (atLeast 5 X : ℝ)) =o[atTop] fun X => (X:ℝ)^a := by
  obtain ⟨D,B,h⟩ := full_sparse.mp hs
  refine (isBigO_of_le _ ?_).trans_isLittleO (allowance_small D B 0 ha)
  intro X
  have hx := (five_le_excess X).trans (h.excess_bound X)
  have hb := budget_le D B X
  have he : atLeast 5 X ≤ (1+2*B)*Nat.log2 X + 2*(Nat.log2 X)^(D+1) := by omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (allowance_nonneg _ _ _ _)]
  simp only [allowance,Nat.cast_zero, zero_mul, add_zero]
  exact_mod_cast he

end Singmaster.Frequencies
