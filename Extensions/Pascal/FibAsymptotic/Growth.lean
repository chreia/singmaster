module

public import Pascal.FibAsymptotic.Entropy
public import Pascal.Examples.Frequency
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth of the repeated entries in adjacent rows

After division by `φ^(4*i)`, the two parts of the row have limits
`φ^3/5` and `φ^4/5`. Their entropy gives the growth of the logarithm
of the repeated entry.
-/

@[expose] public section

namespace Singmaster.FibFamily

open Filter Real
open scoped Topology goldenRatio

theorem fib_scaled (r : ℕ) :
    Tendsto (fun i : ℕ => (Nat.fib (2*i+r) : ℝ) / φ^(2*i)) atTop (𝓝 (φ^r / √5)) := by
  have h : |ψ / φ| < 1 := by
    rw [abs_div, abs_of_neg goldenConj_neg, abs_of_pos goldenRatio_pos,
      div_lt_iff₀ goldenRatio_pos]
    linarith [neg_one_lt_goldenConj, one_lt_goldenRatio]
  have ht : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f := fun i => i) (fun i => by omega) tendsto_id
  have hz := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).comp ht
  have hh := (((tendsto_const_nhds (x := φ^r)).sub (hz.mul_const (ψ^r))).div_const (√5))
  rw [zero_mul, sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, div_pow, coe_fib_eq, pow_add]
  have := goldenRatio_pos
  field_simp

private theorem row_part_scaled (r : ℕ) :
    Tendsto (fun i : ℕ => ((Nat.fib (2*i+r) * Nat.fib (2*i+3) : ℕ) : ℝ) / φ^(4*i))
      atTop (𝓝 (φ^(r+3) / 5)) := by
  have hh := (fib_scaled r).mul (fib_scaled 3)
  rw [div_mul_div_comm, mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5), ← pow_add] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [Nat.cast_mul, div_mul_div_comm, ← pow_add, show 2*i+2*i = 4*i by omega]

theorem row_scaled :
    Tendsto (fun i : ℕ => (row i : ℝ) / φ^(4*i)) atTop (𝓝 (φ^5 / 5)) :=
  row_part_scaled 2

theorem column_scaled :
    Tendsto (fun i : ℕ => (column i : ℝ) / φ^(4*i)) atTop (𝓝 (φ^3 / 5)) := by
  simpa only [column, Nat.add_zero] using row_part_scaled 0

theorem difference_scaled :
    Tendsto (fun i : ℕ => ((row i - column i : ℕ) : ℝ) / φ^(4*i))
      atTop (𝓝 (φ^4 / 5)) := by
  refine (row_part_scaled 1).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  unfold row column
  rw [Nat.fib_add_two (n := 2*i), Nat.add_mul, Nat.add_sub_cancel_left]

/-- The leading coefficient of `φ^(4*i)` in `log (value i)`. -/
noncomputable def growth : ℝ := φ^4 * log φ / √5

theorem growth_pos : 0 < growth := by
  have := log_pos one_lt_goldenRatio
  have := goldenRatio_pos
  unfold growth
  positivity

private theorem entropy_limit_eq : entropy (φ^5 / 5) (φ^3 / 5) (φ^4 / 5) = growth := by
  have hp := goldenRatio_pos
  have h₁ : φ^5 / 5 / (φ^3 / 5) = φ^2 := by field_simp
  have h₂ : φ^5 / 5 / (φ^4 / 5) = φ := by field_simp
  have hr : 2 * φ^3 + φ^4 = φ^4 * √5 := by
    rw [show √5 = 2 * φ - 1 by unfold Real.goldenRatio; ring,
      ← goldenRatio_pow_sub_goldenRatio_pow 3]
    ring
  unfold entropy growth
  rw [h₁, h₂, log_pow]
  calc
    _ = (2 * φ^3 + φ^4) * log φ / 5 := by norm_num; ring
    _ = _ := by
      rw [hr]
      apply (div_eq_div_iff (by norm_num) (by positivity)).mpr
      rw [mul_right_comm (φ^4 * √5), mul_assoc (φ^4), mul_self_sqrt (by norm_num : (0:ℝ) ≤ 5)]
      ring

private theorem entropy_limit :
    Tendsto (fun i : ℕ =>
      entropy (row i) (column i) (row i - column i : ℕ) / φ^(4*i)) atTop (𝓝 growth) := by
  have hp := goldenRatio_pos
  have hc := (row_scaled.div column_scaled (by positivity)).log (by positivity)
  have hd := (row_scaled.div difference_scaled (by positivity)).log (by positivity)
  rw [← entropy_limit_eq]
  refine ((column_scaled.mul hc).add (difference_scaled.mul hd)).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [entropy_scale _ _ _ (by positivity)]
  rfl

private theorem error_limit :
    Tendsto (fun i : ℕ => log ((row i:ℝ)+1) / φ^(4*i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i : ℕ => 4*i) atTop atTop :=
    tendsto_atTop_mono (f := fun i => i) (fun i => by omega) tendsto_id
  have hp := (tendsto_pow_atTop_atTop_of_one_lt one_lt_goldenRatio).comp ht
  have h₁ := row_scaled.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hp)
  have hrow : Tendsto (fun i : ℕ => row i + 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun i => i) _ tendsto_id
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Nat.zero_le _
    · exact (range hi).1.trans (Nat.le_succ _)
  have hr : Tendsto (fun i : ℕ => (row i : ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp hrow
  have hs : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hh := (hs.comp hr).mul h₁
  rw [zero_mul] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, ← add_div]
  rw [div_mul_div_cancel₀ (by positivity)]

/-- The precise exponential scale of the logarithm of the repeated entry. -/
theorem log_value_scaled :
    Tendsto (fun i : ℕ => log (value i) / φ^(4*i)) atTop (𝓝 growth) := by
  have hlo := entropy_limit.sub error_limit
  rw [sub_zero] at hlo
  have hp := goldenRatio_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo entropy_limit ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with i hi
    have hk : 0 < column i := lt_of_lt_of_le (by decide) (range hi).2.1
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (log_choose_bounds hk (column_lt_row i)).1 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with i hi
    have hk : 0 < column i := lt_of_lt_of_le (by decide) (range hi).2.1
    exact div_le_div_of_nonneg_right (log_choose_bounds hk (column_lt_row i)).2 (by positivity)

end Singmaster.FibFamily
