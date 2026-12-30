/- Adapted the two Type I estimates to an explicit power saving. -/
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
module

public import Pascal.Numeric.VaughanAbel

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Vaughan

open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

structure Data (T : ℕ) (P a b : ℝ) (j l : ℕ) : Prop where
  scale : Scale T P
  cancel : IntCancel T P
  jpos : 1 ≤ j
  lpos : 1 ≤ l
  hj : 1000*j ≤ T
  hl : 1000*l ≤ T
  small : P ^ (4/(T:ℝ)) ≤ |a|
  large : |a| ≤ P ^ ((T:ℝ)/1000)
  error : |b| ≤ |a| * P ^ (-4/(T:ℝ))

variable {T j l : ℕ} {P a b : ℝ}

def wave (P a b : ℝ) (j l : ℕ) (n : ℕ) : ℂ := eC (phase P a b j l n)

theorem scaled (d : Data T P a b j l) {m n : ℕ}
    (hm : 1 ≤ m) (hm' : (m:ℝ) ≤ P ^ (1 / 2 : ℝ)) (hn : n ≤ ⌊4*(P/m)⌋₊) :
    ‖∑ r ∈ Icc (⌊P/m⌋₊ + 1) n, wave P a b j l (m*r)‖ ≤ P / m * P ^ (-sigma T) := by
  have hP := d.scale.pos.le
  have hp : 0 < P := zero_lt_one.trans_le hP
  have m₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m₀ := zero_lt_one.trans_le m₁
  have hL : P ^ (1/5 : ℝ) ≤ P/m := by
    rw [le_div_iff₀ m₀]
    calc
      _ ≤ P ^ (1/5 : ℝ) * P ^ (1/2 : ℝ) :=
        mul_le_mul_of_nonneg_left hm' (Real.rpow_nonneg hp.le _)
      _ ≤ P := by
        rw [← Real.rpow_add hp]
        exact (Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (1:ℝ)/5+1/2 ≤ 1)).trans_eq
          (Real.rpow_one P)
  have hR : P/m ≤ P := div_le_self hp.le m₁
  have hu : P/m/2 ≤ (↑(⌊P/m⌋₊+1) : ℝ) := by
    push_cast
    have hi : 0 < P/m := by positivity
    linarith [Nat.lt_floor_add_one (P/m)]
  have hv : (n:ℝ) ≤ 4*(P/m) :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have hlow : P ^ (1/(T:ℝ)) ≤ |a| :=
    (Real.rpow_le_rpow_of_exponent_le hP
      (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg T))).trans d.small
  have hhigh : |a| ≤ P ^ ((T:ℝ)/100) :=
    d.large.trans (Real.rpow_le_rpow_of_exponent_le hP (by linarith [Nat.cast_nonneg (α:=ℝ) T]))
  have herror : |b| ≤ |a| * P ^ (-1/(T:ℝ)) :=
    d.error.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP
      (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg T))) (abs_nonneg _))
  simpa only [wave, phase, Nat.cast_mul, div_div_eq_mul_div, div_mul_eq_div_div] using
    d.cancel hL hR hu hv d.jpos d.lpos d.hj d.hl hlow hhigh herror

def smallCost (T : ℕ) (P : ℝ) : ℝ :=
  2200 * P * P ^ (-sigma T) * (Real.log P)^3

theorem oneFactor (d : Data T P a b j l) (A B : ArithmeticFunction ℝ)
    (hs : ∀ m : ℕ, P ^ (1 / 2 : ℝ) < m → A m = 0)
    (hA : ∀ m : ℕ, (m:ℝ) ≤ 8*P → |A m| ≤ 10*Real.log P)
    (hb : ∀ k, 0 ≤ B k) (hmono : Monotone B)
    (hB : ∀ k : ℕ, (k:ℝ) ≤ 8*P → B k ≤ 10*Real.log P) :
    ‖series P (wave P a b j l) (A*B)‖ ≤ smallCost T P := by
  have hp : 0 < P := zero_lt_one.trans d.scale.pos
  have hl : 0 ≤ Real.log P := Real.log_nonneg d.scale.pos.le
  let K := 200 * (Real.log P)^2 * P * P ^ (-sigma T)
  have hK : 0 ≤ K := by unfold K; positivity
  rw [convolution]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ m ∈ Icc 1 ⌊4*P⌋₊, K*(1/(m:ℝ))) ?_ ?_)
  · refine sum_le_sum fun m hm => ?_
    obtain ⟨hm,hu⟩ := mem_Icc.mp hm
    rw [row hp hm]
    by_cases hm' : (m:ℝ) ≤ P ^ (1/2 : ℝ)
    · have m₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hm8 : (m:ℝ) ≤ 8*P :=
        ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity : 0 ≤ 4*P))).trans (by linarith)
      have hk8 : (⌊4*(P/m)⌋₊ : ℝ) ≤ 8*P :=
        (Nat.floor_le (by positivity : 0 ≤ 4*(P/m))).trans (by linarith [div_le_self hp.le m₁])
      have hb' := abel (fun k => B k) hb hmono (fun k => wave P a b j l (m*k))
        (⌊P/m⌋₊+1) ⌊4*(P/m)⌋₊ (P/m * P ^ (-sigma T)) (by positivity)
        (fun n hn => scaled d hm hm' (mem_Icc.mp hn).2)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ 10*Real.log P * (2*(10*Real.log P)*(P/m*P ^ (-sigma T))) := by
          apply mul_le_mul (hA m hm8) (hb'.trans _) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB _ hk8) (by norm_num)) (by positivity)
        _ = K * (1/(m:ℝ)) := by unfold K; ring
    · rw [hs m (lt_of_not_ge hm'), Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
  · rw [← mul_sum]
    calc
      _ ≤ K * (11*Real.log P) := mul_le_mul_of_nonneg_left (harmonic_scale d.scale) hK
      _ = _ := by unfold K smallCost; ring

theorem first (d : Data T P a b j l) :
    ‖series P (wave P a b j l) (vT1 P)‖ ≤ smallCost T P := by
  refine oneFactor d (truncLE (μ : ArithmeticFunction ℝ) (vY P)) ArithmeticFunction.log
    ?_ ?_ (fun k => Real.log_natCast_nonneg k) t1_nat_monotone_log (fun _ hk => bounded_log d.scale hk)
  · intro m hm
    have hy : vY P < m := lt_of_le_of_lt
      (Real.rpow_le_rpow_of_exponent_le d.scale.pos.le (by norm_num : (1:ℝ)/4 ≤ 1/2)) hm
    rw [truncLE_apply, ite_eq_right hy.not_ge]
  · exact fun m _ => (t1_trunc_mu_le _ _).trans (by linarith [scale_log d.scale])

theorem second (d : Data T P a b j l) :
    ‖series P (wave P a b j l) (vA P * ζ)‖ ≤ smallCost T P := by
  refine oneFactor d _ _ (t1_vA_support (zero_lt_one.trans d.scale.pos))
    (fun m hm => (t1_vA_apply_le _ _).trans (bounded_log d.scale hm)) ?_ ?_ ?_
  · intro k
    by_cases hk : k = 0 <;> simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hk]
  · intro x y hxy
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx, hy]
    omega
  · intro k _
    by_cases hk : k = 0 <;> simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hk]
    all_goals linarith [scale_log d.scale]

end Singmaster.Numeric.Vaughan
