module

public import Pascal.Numeric.FourierKernel
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Finite approximation to the reciprocal phase

The elementary recursion for negative binomial coefficients gives a
remainder estimate for all nonnegative increments. No differentiation
or infinite series is needed.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Finset Real

def trunc (j m : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ range m, (j.multichoose r : ℝ) * (-t)^r

theorem coeff_bounds {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    1 ≤ (j.multichoose r : ℝ) ∧ (j.multichoose r : ℝ) ≤ 2^(j+r) := by
  rw [Nat.multichoose_eq]
  constructor
  · exact_mod_cast Nat.choose_pos (show r ≤ j+r-1 by omega)
  · exact_mod_cast (Nat.choose_le_two_pow (j+r-1) r).trans
      (Nat.pow_le_pow_right (by decide) (show j+r-1 ≤ j+r by omega))

theorem trunc_step (j m : ℕ) (t : ℝ) :
    trunc (j+1) (m+1) t = trunc j (m+1) t - t * trunc (j+1) m t := by
  unfold trunc
  rw [sum_range_succ', sum_range_succ' _ m, mul_sum]
  simp only [Nat.multichoose_zero_right, Nat.cast_one, pow_zero, one_mul]
  rw [add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun r _ => by
    rw [Nat.multichoose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem trunc_bound {t : ℝ} (ht : 0 ≤ t) (j m : ℕ) :
    |((1+t)⁻¹)^j - trunc j m t| ≤ 2^(j+m) * t^m := by
  induction m generalizing j with
  | zero =>
    simp only [trunc,range_zero,sum_empty,sub_zero,pow_zero,mul_one,Nat.add_zero]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_one_of_one_le₀
      (show 1 ≤ 1+t by linarith)).trans (by norm_num)) _
  | succ m ih =>
    induction j with
    | zero =>
      simp only [trunc, sum_range_succ', Nat.multichoose_zero_succ, Nat.cast_zero,
        zero_mul, sum_const_zero, Nat.multichoose_zero_right, Nat.cast_one,
        pow_zero, one_mul, zero_add, sub_self, abs_zero]
      positivity
    | succ j hj =>
      have he : ((1+t)⁻¹)^(j+1) = ((1+t)⁻¹)^j - t * ((1+t)⁻¹)^(j+1) := by
        rw [pow_succ]
        field_simp
        ring
      rw [trunc_step,he,sub_sub_sub_comm,← mul_sub]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg ht]
      apply (add_le_add hj (mul_le_mul_of_nonneg_left (ih (j+1)) ht)).trans
      rw [show j+1+m = j+(m+1) by omega,
        show j+1+(m+1) = j+(m+1)+1 by omega, pow_succ (2:ℝ) (j+(m+1)), pow_succ t]
      exact (by ring : _ = _).le

/-- The unsigned numerator of the coefficient of order r,
scaled by the r-th power of the row length. -/
def component (Y : ℝ) (j r n : ℕ) : ℝ :=
  (j.multichoose r : ℝ) * (Y/n)^(j+r)

def alpha (Y a b : ℝ) (j l n r : ℕ) : ℝ :=
  (-1:ℝ)^r * (a * component Y j r n + b * component Y l r n) / Y^r

def polyPhase (k : ℕ) (Y a b : ℝ) (j l n u : ℕ) : ℝ :=
  phase Y a b j l n + ∑ i : Fin k, (u:ℝ)^(i.val+1) * alpha Y a b j l n (i.val+1)

theorem poly_eq {Y : ℝ} (hY : 0 < Y) {n : ℕ} (hn : 0 < (n:ℝ))
    (k : ℕ) (a b : ℝ) (j l u : ℕ) :
    polyPhase k Y a b j l n u =
      a * (Y/n)^j * trunc j (k+1) (u/n) + b * (Y/n)^l * trunc l (k+1) (u/n) := by
  unfold polyPhase phase trunc
  rw [sum_range_succ',sum_range_succ' _ k, mul_add, mul_add (b * _), add_add_add_comm]
  simp only [Nat.multichoose_zero_right,Nat.cast_one,pow_zero,mul_one]
  rw [add_comm, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, mul_sum, mul_sum,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [alpha,component,component,pow_add (Y / n) j,pow_add (Y / n) l,
    neg_eq_neg_one_mul (↑u/↑n : ℝ),mul_pow]
  simp only [div_pow]
  field_simp

theorem one_diff {Y : ℝ} {n : ℕ} (hn : 0 < (n:ℝ)) (a : ℝ) (j k u : ℕ) :
    |a * (Y/↑(n+u : ℕ))^j - a * (Y/n)^j * trunc j (k+1) (u/n)| ≤
      |a| * |Y/n|^j * (2^(j+(k+1)) * ((u:ℝ)/n)^(k+1)) := by
  have he : Y / ↑(n+u : ℕ) = Y/n * (1+(u:ℝ)/n)⁻¹ := by
    push_cast
    field_simp
  rw [he, mul_pow, ← mul_assoc, ← mul_sub, abs_mul, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (trunc_bound (by positivity) _ _) (by positivity)

theorem diff {Y : ℝ} (hY : 0 < Y) {n : ℕ} (hn : 0 < (n:ℝ))
    (k : ℕ) (a b : ℝ) (j l u : ℕ) :
    |phase Y a b j l (n+u) - polyPhase k Y a b j l n u| ≤
      (|a| * |Y/n|^j * 2^(j+(k+1)) + |b| * |Y/n|^l * 2^(l+(k+1))) *
        ((u:ℝ)/n)^(k+1) := by
  rw [poly_eq hY hn,phase,add_sub_add_comm,add_mul,mul_assoc (|a| * _),mul_assoc (|b| * _)]
  exact (abs_add_le _ _).trans (add_le_add (one_diff hn a j k u) (one_diff hn b l k u))

end Singmaster.Taylor
