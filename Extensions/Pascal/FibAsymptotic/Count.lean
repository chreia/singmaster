module

public import Pascal.FibAsymptotic.Spacing
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Counting the Fibonacci family

The inverse of the double logarithm scale has a bounded rounding error.
Both endpoints of its limiting interval come from consecutive values.
-/

@[expose] public section

namespace Singmaster.FibFamily

open Filter Real
open scoped Topology goldenRatio Asymptotics

/-- Count distinct adjacent repetitions up to and including `X`. -/
noncomputable def indexCount (X : ℕ) : ℕ := {t : ℕ | t ≤ X ∧ Occurs t}.ncard

theorem indexCount_eq (X : ℕ) :
    indexCount X = {i : ℕ | 0 < i ∧ value i ≤ X}.ncard := by
  have hh : {t : ℕ | t ≤ X ∧ Occurs t} = value '' {i : ℕ | 0 < i ∧ value i ≤ X} := by
    ext t
    constructor
    · rintro ⟨ht,ho⟩
      obtain ⟨i,rfl⟩ := occurs_iff.mp ho
      exact ⟨i+1,⟨Nat.succ_pos _,ht⟩,rfl⟩
    · rintro ⟨i,⟨hi,ht⟩,rfl⟩
      cases i with
      | zero => exact absurd hi (by decide)
      | succ i => exact ⟨ht,occurs_iff.mpr ⟨i,rfl⟩⟩
  rw [indexCount, hh, Set.ncard_image_of_injective _ value_mono.injective]

private theorem occurs_finite (X : ℕ) : {t : ℕ | t ≤ X ∧ Occurs t}.Finite :=
  (Set.finite_Iic X).subset fun _ h => h.1

theorem le_indexCount_iff {X : ℕ} (hX : 1 ≤ X) (i : ℕ) :
    i ≤ indexCount X ↔ value i ≤ X := by
  constructor
  · intro hi
    cases i with
    | zero => exact (show value 0 = 1 by decide).trans_le hX
    | succ i =>
      by_contra! hv
      have hu : indexCount X ≤ i := by
        refine le_trans (Set.ncard_le_ncard ?_ (occurs_finite (value i))) (count i).le
        rintro t ⟨ht,ho⟩
        obtain ⟨j,rfl⟩ := occurs_iff.mp ho
        have hj := value_mono.lt_iff_lt.mp (ht.trans_lt hv)
        exact ⟨value_mono.monotone (Nat.le_of_lt_succ hj), ho⟩
      omega
  · intro hi
    refine (count i).ge.trans (Set.ncard_le_ncard ?_ (occurs_finite X))
    exact fun _ ht => ⟨ht.1.trans hi,ht.2⟩

theorem indexCount_bracket {X : ℕ} (hX : 1 ≤ X) :
    value (indexCount X) ≤ X ∧ X < value (indexCount X + 1) :=
  ⟨(le_indexCount_iff hX _).mp le_rfl,
    lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((le_indexCount_iff hX _).mpr h)⟩

theorem indexCount_tendsto : Tendsto indexCount atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop (value i), eventually_ge_atTop 1] with X hv hX
  exact (le_indexCount_iff hX i).mpr hv

/-- The error in counting, before dividing by the step size, is trapped
between two explicit constants up to an arbitrarily small error. -/
theorem count_location {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      log growth - ε < log (log X) - indexCount X * (4 * log φ) ∧
      log (log X) - indexCount X * (4 * log φ) < log growth + 4 * log φ + ε := by
  have h₁ := loglog_value_centered.eventually_const_lt (sub_lt_self _ hε)
  have h₂ := loglog_value_centered.eventually_lt_const (lt_add_of_pos_right _ hε)
  have ht := (tendsto_add_atTop_nat 1).comp indexCount_tendsto
  filter_upwards [indexCount_tendsto.eventually h₁, ht.eventually h₂,
    indexCount_tendsto.eventually (eventually_gt_atTop 0), eventually_ge_atTop 1] with X hl hu hi hx
  obtain ⟨hlo,hhi⟩ := indexCount_bracket hx
  have hX : (value (indexCount X):ℝ) ≤ X := by exact_mod_cast hlo
  have hX' : (X:ℝ) ≤ value (indexCount X + 1) := by exact_mod_cast hhi.le
  have hpos := zero_lt_one.trans (value_one_lt hi)
  have hlog := log_le_log hpos hX
  have hlow := log_le_log (log_value_pos hi) hlog
  have hupp := log_le_log ((log_value_pos hi).trans_le hlog)
    (log_le_log (hpos.trans_le hX) hX')
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hu
  constructor <;> linarith

theorem loglog_atTop : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem indexCount_limit :
    Tendsto (fun X : ℕ => (indexCount X : ℝ) / log (log X)) atTop (𝓝 (1 / (4 * log φ))) := by
  have hz (c : ℝ) := (tendsto_const_nhds (x := c)).div_atTop loglog_atTop
  have he : Tendsto (fun X : ℕ =>
      (log (log X) - indexCount X * (4 * log φ)) / log (log X)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hz (log growth - 1))
      (hz (log growth + 4 * log φ + 1)) ?_ ?_
    · filter_upwards [count_location zero_lt_one,
        loglog_atTop.eventually (eventually_gt_atTop 0)] with X hx hX
      exact div_le_div_of_nonneg_right hx.1.le hX.le
    · filter_upwards [count_location zero_lt_one,
        loglog_atTop.eventually (eventually_gt_atTop 0)] with X hx hX
      exact div_le_div_of_nonneg_right hx.2.le hX.le
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub he).div_const (4 * log φ)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [loglog_atTop.eventually (eventually_gt_atTop 0)] with X hx
  have := log_pos one_lt_goldenRatio
  field_simp
  ring

/-- The positive Fibonacci indices with entry at most `X` have this asymptotic. -/
theorem index_asymptotic :
    (fun X : ℕ => ({i : ℕ | 0 < i ∧ value i ≤ X}.ncard : ℝ)) ~[atTop]
    (fun X : ℕ => log (log X) / (4 * log φ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hh := indexCount_limit.mul_const (4 * log φ)
  have := log_pos one_lt_goldenRatio
  rw [div_mul_cancel₀ _ (by positivity)] at hh
  refine hh.congr' (Eventually.of_forall fun X => ?_)
  simp only [Pi.div_apply, indexCount_eq, div_div_eq_mul_div, div_mul_eq_mul_div]

end Singmaster.FibFamily
