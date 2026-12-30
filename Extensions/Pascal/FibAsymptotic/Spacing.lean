module

public import Pascal.FibAsymptotic.Growth

/-!
# The logarithmic spacing of adjacent repetitions
-/

@[expose] public section

namespace Singmaster.FibFamily

open Filter Real
open scoped Topology goldenRatio

theorem value_one_lt {i : ℕ} (hi : 0 < i) : (1:ℝ) < value i := by
  exact_mod_cast (show 1 < value i from (show 1 = value 0 by decide).trans_lt (value_mono hi))

theorem log_value_pos {i : ℕ} (hi : 0 < i) : 0 < log (value i) := log_pos (value_one_lt hi)

/-- The intercept as well as the slope of the double logarithm is explicit. -/
theorem loglog_value_centered :
    Tendsto (fun i : ℕ => log (log (value i)) - i * (4 * log φ)) atTop (𝓝 (log growth)) := by
  refine (log_value_scaled.log growth_pos.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have := goldenRatio_pos
  rw [log_div (log_value_pos hi).ne' (by positivity), log_pow]
  push_cast
  ring

/-- The limiting exponent relating consecutive values. -/
theorem log_ratio_limit :
    Tendsto (fun i : ℕ => log (value (i+1)) / log (value i)) atTop (𝓝 (φ^4)) := by
  have ht := ((log_value_scaled.comp (tendsto_add_atTop_nat 1)).div
    log_value_scaled growth_pos.ne').mul_const (φ^4)
  rw [div_self growth_pos.ne', one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp only [Pi.div_apply, Function.comp_apply, Nat.mul_add, Nat.mul_one, pow_add]
  have := goldenRatio_pos
  have := log_value_pos hi
  field_simp

theorem spacing_exponent : φ^4 = (7 + 3 * √5) / 2 := by
  rw [show φ^4 = φ^2 * φ^2 by ring, goldenRatio_sq]
  have hr : √5 = 2 * φ - 1 := by unfold Real.goldenRatio; ring
  rw [hr]
  nlinarith [goldenRatio_sq]

/-- Every smaller power is exceeded by all sufficiently late successive entries. -/
theorem eventual_value_spacing {β : ℝ} (hb : β < φ^4) :
    ∀ᶠ i : ℕ in atTop, (value i : ℝ)^β < value (i+1) := by
  filter_upwards [log_ratio_limit.eventually (lt_mem_nhds hb), eventually_gt_atTop 0] with i he hi
  have hu := zero_lt_one.trans (value_one_lt hi)
  have hv := zero_lt_one.trans (value_one_lt (Nat.succ_pos i))
  rw [← log_lt_log_iff (by positivity) hv, log_rpow hu]
  exact (lt_div_iff₀ (log_value_pos hi)).mp he

/-- A gap for consecutive entries holds for all pairs of large adjacent repetitions. -/
theorem occurs_gap {f : ℕ → ℝ} (h : ∀ᶠ i : ℕ in atTop, f (value i) < value (i+1)) :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v → Occurs u → Occurs v → f u < v := by
  obtain ⟨I,hI⟩ := eventually_atTop.1 h
  refine ⟨value I, ?_⟩
  intro u v hu huv hou hov
  obtain ⟨i,rfl⟩ := occurs_iff.mp hou
  obtain ⟨j,rfl⟩ := occurs_iff.mp hov
  refine (hI (i+1) (value_mono.le_iff_le.mp hu)).trans_le ?_
  exact_mod_cast value_mono.monotone (Nat.succ_le_of_lt (value_mono.lt_iff_lt.mp huv))

theorem occurs_spacing_of_eventual {β : ℝ}
    (h : ∀ᶠ i : ℕ in atTop, (value i : ℝ)^β < value (i+1)) :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v → Occurs u → Occurs v → (u:ℝ)^β < v :=
  occurs_gap (f := fun n => (n:ℝ)^β) h

theorem occurs_spacing {β : ℝ} (hb : β < φ^4) :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v → Occurs u → Occurs v → (u:ℝ)^β < v :=
  occurs_spacing_of_eventual (eventual_value_spacing hb)

end Singmaster.FibFamily
