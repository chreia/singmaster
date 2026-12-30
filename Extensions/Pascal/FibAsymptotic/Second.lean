module

public import Pascal.FibAsymptotic.Linear
public import Pascal.FibAsymptotic.Spacing
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# A relative asymptotic for the Fibonacci entries

Stirling's formula gives the prefactor as well as the exponential term.
The second term in the logarithm decides the power gap at the limiting
exponent itself.
-/

@[expose] public section

namespace Singmaster.FibFamily

open Filter Real
open scoped Topology goldenRatio Asymptotics

private noncomputable def remainder (n : ℕ) : ℝ :=
  log n.factorial - n * log n + n - log n / 2

private theorem remainder_limit :
    Tendsto remainder atTop (𝓝 (log (2 * π) / 2)) := by
  have hh := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const (log 2 / 2)
  rw [log_sqrt pi_pos.le, show log π / 2 + log 2 / 2 = log (2 * π) / 2 by
    rw [log_mul (by norm_num) pi_pos.ne']; ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [remainder, Stirling.log_stirlingSeq_formula, log_mul (by norm_num) (by positivity),
    log_div (by positivity) (exp_pos _).ne', log_exp]
  ring

private theorem log_choose_eq {n k : ℕ} (hk : 0 < k) (h : k < n) :
    log (n.choose k) = entropy n k (n-k : ℕ) +
      (remainder n - remainder k - remainder (n-k)) +
      (log n - log k - log (n-k : ℕ)) / 2 := by
  have hn := hk.trans h
  have hd : 0 < n-k := by omega
  have hc := Nat.choose_pos h.le
  have he := congrArg (fun x : ℕ => log x) (Nat.choose_mul_factorial_mul_factorial h.le)
  change log ((n.choose k * k.factorial * (n-k).factorial : ℕ) : ℝ) = log n.factorial at he
  rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at he
  unfold entropy remainder
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    ← he, Nat.cast_sub h.le]
  ring

private theorem log_centered {f : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun i => (f i : ℝ) / φ^(4*i)) atTop (𝓝 c)) :
    Tendsto (fun i : ℕ => log (f i) - i * (4 * log φ)) atTop (𝓝 (log c)) := by
  refine (hf.log hc.ne').congr' ?_
  filter_upwards [(tendsto_of_scaled hc hf).eventually (eventually_gt_atTop 0)] with i hi
  have := goldenRatio_pos
  rw [log_div (by positivity) (by positivity), log_pow]
  push_cast
  ring

private theorem half_log :
    Tendsto (fun i : ℕ =>
      (log (row i) - log (column i) - log (row i - column i : ℕ)) / 2 +
      i * (2 * log φ)) atTop (𝓝 ((log 5 - 2 * log φ) / 2)) := by
  have hp := goldenRatio_pos
  have hr := log_centered (by positivity) row_scaled
  have hc := log_centered (by positivity) column_scaled
  have hd := log_centered (by positivity) difference_scaled
  have hh := ((hr.sub hc).sub hd).div_const 2
  have he : (log (φ^5/5) - log (φ^3/5) - log (φ^4/5)) / 2 = (log 5 - 2 * log φ) / 2 := by
    rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_pow, log_pow, log_pow]
    push_cast
    ring
  rw [he] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  ring

/-- The constant term after the leading exponential and linear terms. -/
theorem log_value_centered :
    Tendsto (fun i : ℕ => log (value i) - growth * φ^(4*i) + i * (2 * log φ))
      atTop (𝓝 (log (5 / (2 * π * φ^4)) / 2)) := by
  have hr := ((remainder_limit.comp row_tendsto).sub (remainder_limit.comp column_tendsto)).sub
    (remainder_limit.comp difference_tendsto)
  have hh := (entropy_centered.add hr).add half_log
  have hp := goldenRatio_pos
  have he : -log φ + (log (2 * π) / 2 - log (2 * π) / 2 - log (2 * π) / 2) +
      (log 5 - 2 * log φ) / 2 = log (5 / (2 * π * φ^4)) / 2 := by
    rw [log_div (by norm_num : (5:ℝ) ≠ 0) (by positivity), log_mul (by positivity : 2 * π ≠ 0)
      (by positivity : φ^4 ≠ 0), log_pow]
    push_cast
    ring
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hk : 0 < column i := lt_of_lt_of_le (by decide) (range hi).2.1
  simp only [Function.comp_apply, value, log_choose_eq hk (column_lt_row i)]
  ring

/-- A relative asymptotic for the entries. -/
theorem value_asymptotic :
    (fun i : ℕ => (value i : ℝ)) ~[atTop]
      (fun i : ℕ => √(5 / (2 * π * φ^4)) * exp (growth * φ^(4*i)) / φ^(2*i)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hp := goldenRatio_pos
  have hs : 0 < 5 / (2 * π * φ^4) := by positivity
  have ht := log_value_centered.sub_const (log (5 / (2 * π * φ^4)) / 2)
  rw [sub_self] at ht
  have hh := Real.continuous_exp.continuousAt.tendsto.comp ht
  rw [exp_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hv := zero_lt_one.trans (value_one_lt hi)
  simp only [Function.comp_apply, Pi.div_apply]
  rw [← log_sqrt hs.le, show (i:ℝ) * (2 * log φ) = log (φ^(2*i)) by
    rw [log_pow]; push_cast; ring, exp_sub, exp_add, exp_sub, exp_log hv,
    exp_log (by positivity), exp_log (by positivity)]
  field_simp

/-- The excess over the limiting power law grows linearly on the logarithmic scale. -/
theorem log_gap_limit :
    Tendsto (fun i : ℕ => (log (value (i+1)) - φ^4 * log (value i)) / i)
      atTop (𝓝 ((φ^4 - 1) * (2 * log φ))) := by
  have hd := ((log_value_centered.comp (tendsto_add_atTop_nat 1)).sub
    (log_value_centered.const_mul (φ^4))).sub_const (2 * log φ)
  have hh := (hd.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add_const
    ((φ^4 - 1) * (2 * log φ))
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply, Nat.mul_add, Nat.mul_one, pow_add, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem value_spacing_endpoint :
    ∀ᶠ i : ℕ in atTop, (value i : ℝ)^(φ^4) < value (i+1) := by
  have hp : 0 < (φ^4 - 1) * (2 * log φ) := by
    have h₁ := sub_pos.mpr (one_lt_pow₀ one_lt_goldenRatio (by decide : (4:ℕ) ≠ 0))
    have := log_pos one_lt_goldenRatio
    positivity
  filter_upwards [log_gap_limit.eventually_const_lt hp,
    eventually_gt_atTop 0] with i he hi
  have hu := zero_lt_one.trans (value_one_lt hi)
  have hv := zero_lt_one.trans (value_one_lt (Nat.succ_pos i))
  rw [← log_lt_log_iff (by positivity) hv, log_rpow hu]
  have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < i)).mp he
  rw [zero_mul] at hh
  exact sub_pos.mp hh

/-- The exact threshold for a uniform eventual power gap. -/
theorem value_spacing_iff (β : ℝ) :
    (∀ᶠ i : ℕ in atTop, (value i : ℝ)^β < value (i+1)) ↔ β ≤ φ^4 := by
  constructor
  · intro hh
    apply le_of_tendsto_of_tendsto tendsto_const_nhds log_ratio_limit
    filter_upwards [hh, eventually_gt_atTop 0] with i he hi
    have hu := zero_lt_one.trans (value_one_lt hi)
    have hv := zero_lt_one.trans (value_one_lt (Nat.succ_pos i))
    rw [← log_lt_log_iff (by positivity) hv, log_rpow hu] at he
    exact (le_div_iff₀ (log_value_pos hi)).mpr he.le
  · intro hh
    rcases hh.eq_or_lt with rfl | hl
    · exact value_spacing_endpoint
    · exact eventual_value_spacing hl

theorem occurs_spacing_endpoint :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v → Occurs u → Occurs v → (u:ℝ)^(φ^4) < v :=
  occurs_spacing_of_eventual value_spacing_endpoint

end Singmaster.FibFamily
