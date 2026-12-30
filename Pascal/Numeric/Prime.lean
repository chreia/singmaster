module

public import Pascal.Numeric.Scale
public import Pascal.Numeric.Lambda
public import Mathlib.NumberTheory.Chebyshev

/-!
# Removing prime powers and normalizing the prime sum
-/

@[expose] public section
noncomputable section
namespace Singmaster.Numeric

open Real Finset Chebyshev
open ArithmeticFunction hiding log id

variable {T : ℕ} {P : ℝ}

theorem Scale.log_big (s : Scale T P) : (1000000 : ℝ) ≤ log P := by
  apply (base_large s.large).trans
  apply le_trans _ s.huge
  exact le_self_pow₀ (by linarith [base_large s.large]) (by decide)

theorem Scale.base_big (s : Scale T P) : 1000000 ≤ P := by
  have h := s.log_big
  linarith [log_le_sub_one_of_pos (zero_lt_one.trans s.pos)]

theorem eps_pos (ht : 1000000 ≤ T) : 0 < eps T := by
  have : 0 < T := by omega
  unfold eps
  positivity

theorem eps_le (ht : 1000000 ≤ T) : eps T ≤ 1 := by
  have h : 1 ≤ (T:ℝ) := by linarith [base_large ht]
  exact div_le_one_of_le₀ (one_le_pow₀ h) (by positivity)

theorem Scale.sqrt_margin (s : Scale T P) : 32 * log P * (T:ℝ)^50 ≤ √P := by
  have ht := base_large s.large
  have hl := s.log_big
  have ht₁ : 1 ≤ (T:ℝ) := by linarith
  have hpos := log_pos s.pos
  have hσ : sigma T / 10 ≤ 1 / 2 := by
    have hu : 1 ≤ (T:ℝ)^10 := one_le_pow₀ ht₁
    have hv : sigma T ≤ 1 := div_le_one_of_le₀ hu (by positivity)
    linarith
  refine le_trans ?_ (s.logs.le.trans ?_)
  · rw [mul_pow]
    have hc : 32 * (T:ℝ)^50 ≤ (T:ℝ)^100 :=
      calc
        _ ≤ (T:ℝ) * T^50 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (T:ℝ)^51 := by ring
        _ ≤ _ := pow_le_pow_right₀ ht₁ (by decide)
    have hd : log P ≤ (log P)^100 := le_self_pow₀ (by linarith) (by decide)
    rw [mul_right_comm]
    exact mul_le_mul hc hd hpos.le (by positivity)
  · rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le s.pos.le hσ

theorem Scale.prime_error (s : Scale T P) :
    2 * √(4*P) * log (4*P) ≤ P * eps T / 4 := by
  have hp := s.base_big
  have hp₀ : 0 < P := by linarith
  have ht : 0 < (T:ℝ) := by linarith [base_large s.large]
  have h₁ : √(4*P) = 2*√P := by
    rw [sqrt_mul (by norm_num), show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]]
  have h₂ : log (4*P) ≤ 2 * log P := by
    rw [log_mul (by norm_num) hp₀.ne']
    linarith only [log_le_log (by norm_num) (by linarith : 4 ≤ P)]
  rw [h₁]
  apply (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * (2 * √P) by positivity)).trans
  rw [eps, one_div, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  calc
    _ = (32 * log P * (T:ℝ)^50) * √P := by ring
    _ ≤ √P * √P := mul_le_mul_of_nonneg_right s.sqrt_margin (sqrt_nonneg P)
    _ = _ := mul_self_sqrt hp₀.le

theorem weight_eq (hp : 0 ≤ P) : weight P = θ (4*P) - θ P := by
  have hm : ⌊P⌋₊ ≤ ⌊4*P⌋₊ := Nat.floor_mono (by linarith)
  have hd : Disjoint (Ioc 0 ⌊P⌋₊) (Ioc ⌊P⌋₊ ⌊4*P⌋₊) := by
    refine disjoint_left.mpr (fun x hx hy => ?_)
    exact (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2
  unfold weight primes band theta
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hm, sum_filter, sum_filter, sum_filter,
    sum_union hd, add_sub_cancel_left]

theorem log_two_min : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem weight_lower (s : Scale T P) : P/2 ≤ weight P := by
  have hp := s.base_big
  have hp₀ : 0 ≤ P := by linarith
  have hn : (7:ℝ) ≤ (⌊4*P⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (4*P)]
  have hψ : (4*P - 1)* log 2 ≤ ψ (4*P) := by
    rw [psi_eq_psi_coe_floor]
    refine le_trans ?_ (psi_ge_of_seven_le (by exact_mod_cast hn))
    exact mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor _).le (log_nonneg (by norm_num))
  have hθ := theta_le_log4_mul_x hp₀
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
  rw [h4] at hθ
  have htail : ψ (4*P) - θ (4*P) ≤ P/4 := by
    refine (psi_sub_theta_le (by linarith)).trans (s.prime_error.trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (eps_le s.large) hp₀]
  rw [weight_eq hp₀]
  linarith only [hp, hθ, hψ, htail,
    mul_le_mul_of_nonneg_left log_two_min (by linarith : 0 ≤ 2*P - 1)]

theorem weight_pos (s : Scale T P) : 0 < weight P :=
  lt_of_lt_of_le (by linarith [s.pos]) (weight_lower s)


theorem removed (s : Scale T P) (f : ℕ → ℝ) :
    ‖(∑ n ∈ band P, ((Λ n : ℝ) : ℂ) * eC (f n)) -
      (∑ p ∈ primes P, (log (p:ℝ) : ℂ) * eC (f p))‖ ≤ P * eps T / 4 := by
  let F : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) * eC (f n)
  have hpr : ∑ p ∈ primes P, (log (p:ℝ) : ℂ) * eC (f p) =
      ∑ n ∈ band P with Nat.Prime n, F n := by
    exact sum_congr rfl fun n hn => by
      unfold F
      rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [hpr]
  change ‖(∑ n ∈ band P, F n) - _‖ ≤ _
  rw [← sum_filter_add_sum_filter_not (band P) Nat.Prime F, add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  have hp := s.base_big
  apply le_trans _ ((psi_sub_theta_le (by linarith : 1 ≤ 4*P)).trans s.prime_error)
  rw [psi_sub_theta_eq_sum_not_prime]
  calc
    _ = ∑ n ∈ band P with ¬ n.Prime, Λ n := by
      apply sum_congr rfl
      intro n hn
      unfold F
      rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro n hn
      obtain ⟨h,hh⟩ := mem_filter.mp hn
      obtain ⟨ha,hb⟩ := mem_Ioc.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt ha,hb⟩,hh⟩

theorem primeCancel (s : Scale T P) (h : LambdaCancel T P) : PrimeCancel T P := by
  intro a b j l hj hl hjT hlT ha hA hb
  let f := phase P a b j l
  let X := ∑ n ∈ band P, ((Λ n : ℝ) : ℂ) * eC (f n)
  let Y := ∑ p ∈ primes P, (log (p:ℝ) : ℂ) * eC (f p)
  have hx : ‖X‖ ≤ P * eps T / 4 := h hj hl hjT hlT ha hA hb
  have hxy : ‖X-Y‖ ≤ P * eps T / 4 := removed s f
  have hw := weight_pos s
  have hy : ‖Y‖ ≤ P/2 * eps T := by
    have hn : ‖Y‖ ≤ ‖X‖ + ‖X-Y‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le X (X-Y)
    linarith
  change ‖Y / (weight P : ℂ)‖ ≤ eps T
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, div_le_iff₀ hw, mul_comm]
  exact hy.trans (mul_le_mul_of_nonneg_right (weight_lower s) (eps_pos s.large).le)

end Singmaster.Numeric
