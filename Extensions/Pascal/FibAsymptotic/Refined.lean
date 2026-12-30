module

public import Pascal.FibAsymptotic.Second

/-!
# The logarithmic factor in the gap between consecutive entries

Eliminating the index between two consecutive instances of the logarithmic
expansion gives an asymptotic in terms of the smaller entry alone.
-/

@[expose] public section

namespace Singmaster.FibFamily

open Filter Real
open scoped Topology goldenRatio

/-- The exponent of the logarithmic factor in the gap. -/
noncomputable def logExponent : ℝ := (φ^4 - 1) / 2

/-- The leading constant for the gap measured in terms of the smaller entry. -/
noncomputable def spacingFactor : ℝ := (2 * π / (√5 * log φ)) ^ logExponent / φ^2

theorem spacingFactor_gt_one : 1 < spacingFactor := by
  have hp := goldenRatio_pos
  have hl := log_pos one_lt_goldenRatio
  have h₅ : (1:ℝ) < √5 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    nlinarith [Real.sqrt_nonneg (5:ℝ)]
  have he : (2:ℝ) < logExponent := by
    unfold logExponent
    linarith [spacing_exponent]
  have hd : (2:ℝ) < 2 * π / (√5 * log φ) := by
    rw [lt_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (sqrt_nonneg (5:ℝ))
    have hu : √5 * (φ - 1) = (5 - √5) / 2 := by
      unfold Real.goldenRatio
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    linarith [two_le_pi]
  unfold spacingFactor
  rw [one_lt_div (by positivity)]
  refine lt_trans ?_ (rpow_lt_rpow_of_exponent_lt (show 1 < 2 * π / (√5 * log φ) by
    linarith) he)
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact pow_lt_pow_left₀ (goldenRatio_lt_two.trans hd) hp.le (by decide)

private theorem log_spacingFactor :
    log (5 / (2 * π * φ^4)) / 2 - φ^4 * (log (5 / (2 * π * φ^4)) / 2) -
      logExponent * log growth - 2 * log φ = log spacingFactor := by
  have hp := goldenRatio_pos
  have hl := log_pos one_lt_goldenRatio
  have hd : 2 * π / (√5 * log φ) = (5 / (2 * π * φ^4) * growth)⁻¹ := by
    unfold growth
    field_simp
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  unfold spacingFactor
  rw [Real.log_div (by positivity : (2 * π / (√5 * log φ)) ^ logExponent ≠ 0)
    (by positivity), log_rpow (by positivity), hd, log_inv,
    log_mul (by positivity : 5 / (2 * π * φ^4) ≠ 0) growth_pos.ne', log_pow]
  unfold logExponent
  push_cast
  ring

/-- The logarithmic correction to the limiting power law. -/
theorem spacing_ratio :
    Tendsto (fun i : ℕ => (value (i+1) : ℝ) /
        ((value i : ℝ)^(φ^4) * (log (value i))^logExponent)) atTop (𝓝 spacingFactor) := by
  have hh := (((log_value_centered.comp (tendsto_add_atTop_nat 1)).sub
    (log_value_centered.const_mul (φ^4))).sub
      (loglog_value_centered.const_mul logExponent)).sub_const (2 * log φ)
  rw [log_spacingFactor] at hh
  have ht := Real.continuous_exp.continuousAt.tendsto.comp hh
  rw [exp_log (zero_lt_one.trans spacingFactor_gt_one)] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hu := zero_lt_one.trans (value_one_lt hi)
  have hv := zero_lt_one.trans (value_one_lt (Nat.succ_pos i))
  have hl := log_value_pos hi
  simp only [Function.comp_apply, Nat.mul_add, Nat.mul_one, pow_add, Nat.cast_add, Nat.cast_one]
  rw [← exp_log (by positivity : 0 < (value (i+1) : ℝ) /
      ((value i : ℝ)^(φ^4) * (log (value i))^logExponent)),
    log_div hv.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hu, log_rpow hl]
  congr 1
  unfold logExponent
  ring

theorem eventual_refined_spacing {a : ℝ} (ha : a < spacingFactor) :
    ∀ᶠ i : ℕ in atTop,
      a * ((value i:ℝ)^(φ^4) * (log (value i))^logExponent) < value (i+1) := by
  filter_upwards [spacing_ratio.eventually_const_lt ha, eventually_gt_atTop 0] with i h hi
  have hu := zero_lt_one.trans (value_one_lt hi)
  have hl := log_value_pos hi
  exact (lt_div_iff₀ (by positivity)).mp h

end Singmaster.FibFamily
