module

public import Pascal.FibAsymptotic.Growth

/-!
# An additive approximation to the entropy of the Fibonacci split

For the two parts of the row, the deviations from their limiting proportions
stay bounded. The two first-order corrections therefore cancel in the entropy.
-/

@[expose] public section

namespace Singmaster.FibFamily

open Filter Real
open scoped Topology goldenRatio

theorem row_column_sum (i : ℕ) :
    row i + column i + 1 = Nat.fib (4*i+4) := by
  unfold row column
  rw [show 4*i+4 = 2*i+1+(2*i+2)+1 by omega, Nat.fib_add (2*i+1) (2*i+2),
    Nat.fib_add_two (n := 2*i+1), Nat.fib_add_two (n := 2*i)]
  nlinarith [cassini i]

private theorem fib_error (n : ℕ) : φ * Nat.fib n - Nat.fib (n+1) = -(ψ^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ, ← neg_mul, ← ih]
    rw [sub_mul, mul_assoc, mul_comm (Nat.fib n : ℝ), ← mul_assoc, goldenRatio_mul_goldenConj,
      ← one_sub_goldenConj]
    ring

private theorem column_error (i : ℕ) :
    φ^2 * column i - row i = -((Nat.fib (2*i+3) : ℝ) / φ^(2*i)) := by
  unfold column row
  rw [Nat.fib_add_two (n := 2*i), Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
    ← mul_assoc, ← sub_mul, goldenRatio_sq, add_mul, one_mul, add_comm (Nat.fib (2*i) : ℝ), add_sub_add_right_eq_sub,
    fib_error, div_eq_mul_inv, ← inv_pow, inv_goldenRatio, (even_two_mul i).neg_pow]
  ring

theorem tendsto_of_scaled {f : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun i => (f i : ℝ) / φ^(4*i)) atTop (𝓝 c)) : Tendsto f atTop atTop := by
  have ht : Tendsto (fun i : ℕ => 4*i) atTop atTop :=
    tendsto_atTop_mono (f := fun i => i) (fun i => by omega) tendsto_id
  have hp := (tendsto_pow_atTop_atTop_of_one_lt one_lt_goldenRatio).comp ht
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (hf.pos_mul_atTop hc hp).congr' (Eventually.of_forall fun i => ?_)
  exact div_mul_cancel₀ _ (pow_ne_zero _ goldenRatio_ne_zero)

theorem row_tendsto : Tendsto row atTop atTop := by
  have := goldenRatio_pos
  exact tendsto_of_scaled (by positivity) row_scaled

theorem column_tendsto : Tendsto column atTop atTop := by
  have := goldenRatio_pos
  exact tendsto_of_scaled (by positivity) column_scaled

theorem difference_tendsto : Tendsto (fun i => row i - column i) atTop atTop := by
  have := goldenRatio_pos
  exact tendsto_of_scaled (by positivity) difference_scaled

private theorem log_bounds {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) :
    (-(a*y-x)/a) * (1 + (a*y-x)/x) ≤ y * log (x/y) - y * log a ∧
      y * log (x/y) - y * log a ≤ -(a*y-x)/a := by
  rw [← mul_sub, ← log_div (by positivity) ha.ne', div_div]
  constructor
  · have h := mul_le_mul_of_nonneg_left
      (one_sub_inv_le_log_of_pos (by positivity : 0 < x/(y*a))) hy.le
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  · have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by positivity : 0 < x/(y*a))) hy.le
    refine h.trans (le_of_eq ?_)
    field_simp
    ring

private theorem centered_part {x y : ℕ → ℝ} {a δ : ℝ} (ha : 0 < a)
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop)
    (hd : Tendsto (fun i => a * y i - x i) atTop (𝓝 δ)) :
    Tendsto (fun i => y i * log (x i / y i) - y i * log a) atTop (𝓝 (-δ/a)) := by
  have hu := hd.neg.div_const a
  have hl := hu.mul ((hd.div_atTop hx).const_add 1)
  rw [add_zero, mul_one] at hl
  have hh : ∀ᶠ i in atTop,
      (-(a*y i-x i)/a) * (1 + (a*y i-x i)/x i) ≤ y i * log (x i/y i) - y i * log a ∧
      y i * log (x i/y i) - y i * log a ≤ -(a*y i-x i)/a := by
    filter_upwards [hx.eventually (eventually_gt_atTop 0),
      hy.eventually (eventually_gt_atTop 0)] with i hi hj
    exact log_bounds hi hj ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hh.mono fun _ h => h.1)
    (hh.mono fun _ h => h.2)

theorem entropy_linear :
    Tendsto (fun i : ℕ => entropy (row i) (column i) (row i - column i : ℕ) -
      ((row i : ℝ) + column i) * log φ) atTop (𝓝 0) := by
  have hp := goldenRatio_pos
  have hc : Tendsto (fun i => φ^2 * column i - row i) atTop (𝓝 (-(φ^3 / √5))) := by
    exact (fib_scaled 3).neg.congr' (Eventually.of_forall fun i => (column_error i).symm)
  have hd : Tendsto (fun i => φ * ((row i - column i : ℕ) : ℝ) - row i) atTop
      (𝓝 (-(-(φ^3 / √5)) / φ)) := by
    refine (hc.neg.div_const φ).congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [Nat.cast_sub (column_lt_row i).le, div_eq_iff goldenRatio_ne_zero]
    have h := congrArg (fun x : ℝ => x * row i) goldenRatio_sq
    linarith
  have hr := (tendsto_natCast_atTop_iff (R := ℝ)).mpr row_tendsto
  have hc' := centered_part (by positivity) hr (tendsto_natCast_atTop_iff.mpr column_tendsto) hc
  have hd' := centered_part hp hr (tendsto_natCast_atTop_iff.mpr difference_tendsto) hd
  have hh := hc'.add hd'
  rw [show -(-(φ^3 / √5)) / φ^2 + -(-(-(φ^3 / √5)) / φ) / φ = 0 by field_simp; ring] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [entropy]
  rw [log_pow, Nat.cast_sub (column_lt_row i).le]
  push_cast
  ring

theorem entropy_centered :
    Tendsto (fun i : ℕ => entropy (row i) (column i) (row i - column i : ℕ) -
      growth * φ^(4*i)) atTop (𝓝 (-log φ)) := by
  have hψ : |ψ| < 1 := by rw [abs_of_neg goldenConj_neg]; linarith [neg_one_lt_goldenConj]
  have ht : Tendsto (fun i : ℕ => 4*i+4) atTop atTop :=
    tendsto_atTop_mono (f := fun i => i) (fun i => by omega) tendsto_id
  have hz := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hψ).comp ht
  have hh := entropy_linear.sub (((hz.div_const (√5)).add_const 1).mul_const (log φ))
  rw [zero_div, zero_add, one_mul, zero_sub] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  have he := congrArg (Nat.cast (R := ℝ)) (row_column_sum i)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, coe_fib_eq, pow_add φ] at he
  simp only [Function.comp_apply, growth]
  rw [show (row i:ℝ) + column i = _ from eq_sub_of_add_eq he]
  ring

end Singmaster.FibFamily
