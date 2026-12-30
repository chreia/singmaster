module

public import Pascal.Cubic.MainTerm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Finset
open scoped Matrix.Norms.Operator

def cols {E : Type} [Semiring E] (z w : E) : Idx → E :=
  ![1,z,z^2,z^3,w,z*w,w^2,z*w^2]

def jets (z w : Mat) : Mat := .of fun i j => cols z w j i 0

theorem taylor_coeff {r : ℝ} (hr : 0 ≤ r) :
    coeff r 0 = j2 ∧ coeff r 1 = j3 r ∧ coeff r 2 = j4 r ∧ coeff r 3 = j5 r ∧
    coeff r 4 = j6 r ∧ coeff r 5 = j7 r := by
  have hp : 0 < 1+r := by positivity
  norm_num [coeff, j2,j3,j4,j5,j6,j7]
  repeat' apply And.intro
  all_goals (field_simp; ring)

theorem taylor {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    mainTerm r (shift 1) = j2 • shift 2 + j3 r • shift 3 + j4 r • shift 4 +
      j5 r • shift 5 + j6 r • shift 6 + j7 r • shift 7 := by
  have h := (series_sum (coeff_bdd hr hr') (shift_norm.trans (by norm_num : (1:ℝ)/512 ≤ 1/2)))
    |>.mul_right (shift 1 ^ 2)
  have e : mainTerm r (shift 1) = ∑ i ∈ range 6, (coeff r i • shift 1 ^ i) * shift 1 ^ 2 := by
    apply h.unique
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [smul_mul_assoc, shift_pow, shift_pow, shift_mul, shift_large (by simp at hi; omega)]
    simp
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := taylor_coeff hr
  rw [e]
  simp only [sum_range_succ, sum_range_zero, zero_add, smul_mul_assoc, shift_pow, shift_mul]
  rw [h₀,h₁,h₂,h₃,h₄,h₅]

theorem taylor_sq {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    mainTerm r (shift 1)^2 =
      (j2^2) • shift 4 + (2*j2*j3 r) • shift 5 +
      (2*j2*j4 r + (j3 r)^2) • shift 6 +
      (2*j2*j5 r + 2*j3 r*j4 r) • shift 7 := by
  rw [taylor hr hr', sq]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, shift_mul, smul_smul,
    Nat.reduceAdd, shift_large (m:=8) (by decide), shift_large (m:=9) (by decide),
    shift_large (m:=10) (by decide), shift_large (m:=11) (by decide),
    shift_large (m:=12) (by decide), shift_large (m:=13) (by decide),
    shift_large (m:=14) (by decide), smul_zero, add_zero]
  module

theorem shift_entry (m : ℕ) (i : Idx) :
    (4096:ℝ)^i.val * shift m i 0 = if i.val = m then 1 else 0 := by
  simp only [shift, of_apply, Fin.val_zero, zero_add]
  split
  · subst m
    rw [← mul_pow]
    norm_num
  · simp

theorem cols_map (Φ : Vec →ₐ[ℝ] Mat) (z w : Vec) (i : Idx) :
    Φ (cols z w i) = cols (Φ z) (Φ w) i := by
  fin_cases i <;> simp [cols]

end Singmaster.Cubic


