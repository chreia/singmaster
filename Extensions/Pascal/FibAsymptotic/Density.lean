module

public import Pascal.FibAsymptotic.Multiplicity

/-!
# Transferring a density of indices to a frequency of entries

An eventual description by a subset of the Fibonacci family gives a two-way
correspondence of limits. The index density need not be known to exist.
-/

@[expose] public section

namespace Singmaster.FibFamily

open Filter Real
open scoped Topology goldenRatio

private theorem count_limit_congr {P Q : ℕ → Prop} {c : ℝ}
    (h : ∀ᶠ t in atTop, P t ↔ Q t)
    (hl : Tendsto (fun X : ℕ => ({t : ℕ | t ≤ X ∧ P t}.ncard : ℝ) / log (log X))
      atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => ({t : ℕ | t ≤ X ∧ Q t}.ncard : ℝ) / log (log X))
      atTop (𝓝 c) := by
  obtain ⟨A,hA⟩ := count_of_eventual_imp (h.mono fun _ ht => ht.mp)
  obtain ⟨B,hB⟩ := count_of_eventual_imp (h.mono fun _ ht => ht.mpr)
  have lo := hl.sub ((tendsto_const_nhds (x := (A:ℝ))).div_atTop loglog_atTop)
  have hi := hl.add ((tendsto_const_nhds (x := (B:ℝ))).div_atTop loglog_atTop)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [loglog_atTop.eventually (eventually_gt_atTop 0)] with X hx
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by exact_mod_cast hA X)) hx.le
  · filter_upwards [loglog_atTop.eventually (eventually_gt_atTop 0)] with X hx
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hB X) hx.le

private theorem selected_count (Q : ℕ → Prop) {X : ℕ} (hX : 1 ≤ X) :
    {t : ℕ | t ≤ X ∧ ∃ i : ℕ, 0 < i ∧ t = value i ∧ Q i}.ncard =
    {i : ℕ | 0 < i ∧ i ≤ indexCount X ∧ Q i}.ncard := by
  rw [← Set.ncard_image_of_injective {i : ℕ | 0 < i ∧ i ≤ indexCount X ∧ Q i}
    value_mono.injective]
  congr 1
  ext t
  constructor
  · rintro ⟨ht,i,hi,rfl,hq⟩
    exact ⟨i,⟨hi,(le_indexCount_iff hX i).mpr ht,hq⟩,rfl⟩
  · rintro ⟨i,⟨hi,hb,hq⟩,rfl⟩
    exact ⟨(le_indexCount_iff hX i).mp hb,i,hi,rfl,hq⟩

/-- A density `δ` among positive indices is equivalent to the coefficient
`δ/(4 log φ)` in the count of the corresponding entries. -/
theorem density_iff {P Q : ℕ → Prop}
    (h : ∀ᶠ t in atTop, P t ↔ ∃ i : ℕ, 0 < i ∧ t = value i ∧ Q i) (δ : ℝ) :
    Tendsto (fun B : ℕ => ({i : ℕ | 0 < i ∧ i ≤ B ∧ Q i}.ncard : ℝ) / B) atTop (𝓝 δ) ↔
    Tendsto (fun X : ℕ => ({t : ℕ | t ≤ X ∧ P t}.ncard : ℝ) / log (log X))
      atTop (𝓝 (δ / (4 * log φ))) := by
  constructor
  · intro hd
    apply count_limit_congr (h.mono fun _ ht => ht.symm)
    have hh := (hd.comp indexCount_tendsto).mul indexCount_limit
    rw [mul_one_div] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      indexCount_tendsto.eventually (eventually_gt_atTop 0)] with X hx hi
    simp only [Function.comp_apply, selected_count Q hx]
    exact div_mul_div_cancel₀ (by positivity)
  · intro hc
    have hp := log_pos one_lt_goldenRatio
    have hh := (count_limit_congr h hc).div indexCount_limit (by positivity)
    rw [div_div_div_cancel_right₀ (by positivity), div_one] at hh
    refine (hh.comp value_mono.tendsto_atTop).congr' ?_
    filter_upwards [value_mono.tendsto_atTop.eventually (eventually_ge_atTop 1),
      (loglog_atTop.comp value_mono.tendsto_atTop).eventually
        (eventually_gt_atTop 0)] with i hi hx
    simp only [Function.comp_apply, Pi.div_apply, selected_count Q hi,
      show indexCount (value i) = i from count i]
    exact div_div_div_cancel_right₀ (ne_of_gt hx) _ _

end Singmaster.FibFamily
