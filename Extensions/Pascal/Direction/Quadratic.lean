module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Linarith

/-!
# The degree of the direction for unequal shifts

Every integral monic factor of the direction polynomial takes unit values at
zero and minus one. These two evaluations determine the possible quadratic
factors, and only the golden ratio polynomial can have a root at least one.
-/

@[expose] public section

namespace Singmaster.Directions

open Polynomial

private theorem low_degree_root {r : ℝ} (hr : 1 ≤ r) {P : ℤ[X]} (hm : P.Monic)
    (he : aeval r P = 0) (hd₀ : 0 < P.natDegree) (hd : P.natDegree < 3)
    (hu : IsUnit (P.eval 0)) (hv : IsUnit (P.eval (-1))) : r ^ 2 = r + 1 := by
  have hu' := Int.isUnit_eq_one_or hu
  have hv' := Int.isUnit_eq_one_or hv
  have hex : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 := by
    simpa [Finset.sum_range_succ] using P.as_sum_range_C_mul_X_pow' hd
  rw [hex] at hu' hv' he
  norm_num at hu' hv' he
  have hlead := hm.coeff_natDegree
  have h₂ : P.coeff 2 = 1 := by
    rcases show P.natDegree = 1 ∨ P.natDegree = 2 by omega with h | h
    · have hz := coeff_eq_zero_of_natDegree_lt (show P.natDegree < 2 by omega)
      rw [h] at hlead
      omega
    · rwa [h] at hlead
  rw [h₂] at he
  have hcases : (P.coeff 0 = -1 ∧ P.coeff 1 = -1) ∨ (-1 ≤ P.coeff 0 ∧ 1 ≤ P.coeff 1) := by
    omega
  rcases hcases with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rw [h₀, h₁] at he
    norm_num at he
    linarith
  · have h₀' : (-1 : ℝ) ≤ P.coeff 0 := by exact_mod_cast h₀
    have h₁' : (1 : ℝ) ≤ P.coeff 1 := by exact_mod_cast h₁
    norm_num at he
    nlinarith

/-- For positive unequal shifts, the real direction at least one has at
least three conjugates over the rationals. -/
theorem direction_degree {a b : ℕ} {r : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hr : 1 ≤ r) (he : r ^ (a+b) = (r+1) ^ a) :
    IsAlgebraic ℚ r ∧ 3 ≤ (minpoly ℚ r).natDegree := by
  let P : ℤ[X] := X ^ (a+b) - (X + C 1) ^ a
  have hm : P.Monic := by
    apply monic_X_pow_sub
    rw [degree_eq_natDegree ((monic_X_add_C (1 : ℤ)).pow a).ne_zero, natDegree_pow_X_add_C]
    exact_mod_cast show a < a + b by omega
  have hz : aeval r P = 0 := by simp [P, he]
  have hi : IsIntegral ℤ r := ⟨P, hm, hz⟩
  have hi' : IsIntegral ℚ r := hi.tower_top
  refine ⟨hi'.isAlgebraic, ?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, (minpoly.monic hi).natDegree_map]
  by_contra! hd
  have hdiv := minpoly.isIntegrallyClosed_dvd hi hz
  have hu : IsUnit (P.eval 0) := by simp [P, zero_pow (show a + b ≠ 0 by omega)]
  have hv : IsUnit (P.eval (-1)) := by
    simp only [P, eval_sub, eval_pow, eval_X, eval_add, eval_C, neg_add_cancel,
      zero_pow ha.ne', sub_zero]
    exact isUnit_one.neg.pow _
  have hgold := low_degree_root hr (minpoly.monic hi) (minpoly.aeval ℤ r)
    (minpoly.natDegree_pos hi) hd (isUnit_of_dvd_unit (eval_dvd hdiv) hu)
    (isUnit_of_dvd_unit (eval_dvd hdiv) hv)
  have hr' : 1 < r := by nlinarith
  rw [← hgold, ← pow_mul] at he
  have := (pow_right_strictMono₀ hr').injective he
  omega

end Singmaster.Directions
