module

public import Pascal.Numeric.Basic

/-!
# Numerical margins for polynomial cancellation

The loss exponent T⁻¹⁰ leaves room for the prescribed powers of log P
once log P is at least T²⁰.
-/

@[expose] public section
noncomputable section

namespace Singmaster.Taylor

open Real

def sigma (T : ℕ) : ℝ := 1 / (T:ℝ)^10

variable {T : ℕ} {P : ℝ}

private theorem root_room (hl : (T:ℝ)^20 ≤ log P) :
    (T:ℝ)^5 ≤ √(√(log P)) := by
  apply le_sqrt_of_sq_le
  apply le_sqrt_of_sq_le
  rw [← pow_mul,← pow_mul]
  exact hl

private theorem root_four {x : ℝ} (hx : 0 ≤ x) : (√(√x))^4 = x := by
  rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg x),sq_sqrt hx]

private theorem root_log {x : ℝ} (hx : 0 < x) : log x ≤ 4 * √(√x) := by
  have h₁ := log_le_sub_one_of_pos (sqrt_pos_of_pos (sqrt_pos_of_pos hx))
  have h₂ := log_pow (√(√x)) 4
  rw [root_four hx.le] at h₂
  norm_num at h₂
  linarith

theorem power_control (ht : 1000000 ≤ T) (hp : 1 < P)
    (hl : (T:ℝ)^20 ≤ log P) :
    (10*(T:ℝ))^(10*T) < P ^ (1/(100*(T:ℝ)^3)) := by
  have ht' : (1000000:ℝ) ≤ T := by exact_mod_cast ht
  have ht₀ : 0 < (T:ℝ) := by linarith
  have ht₁ : 1 ≤ (T:ℝ) := by linarith
  have hp₀ : 0 < P := by linarith
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_rpow hp₀,div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)]
  push_cast
  calc
    _ ≤ (10*(T:ℝ)) * (10*T) * (100*T^3) := by
      have h : log (10*T) ≤ 10*(T:ℝ) := by
        linarith only [log_le_sub_one_of_pos (by positivity : 0 < 10*(T:ℝ))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = 10000 * (T:ℝ)^5 := by ring
    _ < (T:ℝ) * T^5 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = (T:ℝ)^6 := by ring
    _ ≤ (T:ℝ)^20 := pow_le_pow_right₀ ht₁ (by decide)
    _ ≤ _ := hl

theorem log_control (ht : 1000000 ≤ T) (hp : 1 < P)
    (hl : (T:ℝ)^20 ≤ log P) :
    ((T:ℝ)*log P)^100 < P ^ (sigma T / 10) := by
  have ht' : (1000000:ℝ) ≤ T := by exact_mod_cast ht
  have ht₀ : 0 < (T:ℝ) := by linarith
  have hp₀ : 0 < P := by linarith
  have hl₀ := log_pos hp
  let r := √(√(log P))
  have hu : (T:ℝ)^5 ≤ r := root_room hl
  have hr : (T:ℝ) ≤ r :=
    (le_self_pow₀ (show 1 ≤ (T:ℝ) by linarith) (by decide : 5 ≠ 0)).trans hu
  have hr₀ : 0 < r := ht₀.trans_le hr
  have htlog : log (T:ℝ) ≤ r := (log_le_sub_one_of_pos ht₀).trans (by linarith)
  have hllog : log (log P) ≤ 4*r := root_log hl₀
  have hr₂ : (T:ℝ)^10 ≤ r^2 := by
    rw [show 10 = 5*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hu 2
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_rpow hp₀,log_mul ht₀.ne' hl₀.ne',sigma,div_div,
    div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)]
  calc
    _ ≤ 500*r * (r^2*10) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_right hr₂ (by norm_num))
        (by positivity) (by positivity)
      norm_num
      linarith
    _ = 5000 * r^3 := by ring
    _ < r * r^3 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = r^4 := by ring
    _ = _ := root_four hl₀.le

theorem sigma_small (ht : 1000000 ≤ T) : sigma T ≤ 1/(100*(T:ℝ)^3) := by
  have ht' : (1000000:ℝ) ≤ T := by exact_mod_cast ht
  have ht₁ : 1 ≤ (T:ℝ) := by linarith
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc
    _ ≤ (T:ℝ)*T^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (T:ℝ)^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ ht₁ (by decide)

end Singmaster.Taylor
