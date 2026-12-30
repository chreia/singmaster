module

public import Pascal.Numeric.VaughanDyadic

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Vaughan

open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {T j l : ℕ} {P V a b : ℝ}

def dyadCost (T : ℕ) (P : ℝ) : ℝ :=
  10^6 * P * P ^ (-sigma T / 2) * (Real.log P)^3

def largeCost (T : ℕ) (P : ℝ) : ℝ :=
  10^8 * P * P ^ (-sigma T / 2) * (Real.log P)^4

theorem dyad_right (s : Scale T P) (hV : V ≤ 4 * P ^ (3/4:ℝ)) :
    ∀ v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊, |vC P v| ≤ 10*Real.log P := by
  intro v hv
  have hp : 0 < P := zero_lt_one.trans s.pos
  have hv0 : 0 < 2*V := by
    have hm := mem_Ioc.mp hv
    exact Nat.floor_pos.mp (show 0 < ⌊2*V⌋₊ by omega) |>.trans_lt' zero_lt_one
  rw [abs_of_nonneg (t2_vC_nonneg _ _)]
  apply (t2_vC_le _ _).trans
  apply bounded_log s
  have h : P ^ (3/4:ℝ) ≤ P :=
    (Real.rpow_le_rpow_of_exponent_le s.pos.le (by norm_num : (3:ℝ)/4 ≤ 1)).trans_eq
      (Real.rpow_one P)
  exact ((Nat.le_floor_iff hv0.le).mp (mem_Ioc.mp hv).2).trans (by linarith)

theorem third (s : Scale T P) (f : ℕ → ℂ)
    (h : ∀ V : ℝ, vY P ≤ V → V ≤ 4 * P ^ (3/4:ℝ) → ‖dyad P V f‖ ≤ dyadCost T P) :
    ‖series P f (vB P * vC P)‖ ≤ 21*Real.log P * dyadCost T P := by
  have hp : 0 < P := zero_lt_one.trans s.pos
  have hl : 0 ≤ Real.log P := Real.log_nonneg s.pos.le
  have hc : 0 ≤ dyadCost T P := by unfold dyadCost; positivity
  rw [dyadic s]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _r ∈ range (levels P), dyadCost T P) ?_ ?_)
  · refine sum_le_sum fun r _ => ?_
    rcases le_or_gt (node P r) (4*P ^ (3/4:ℝ)) with hv | hv
    · exact h _ (node_low s r) hv
    rw [dyad_zero s f hv, norm_zero]
    exact hc
  rw [sum_const, nsmul_eq_mul, card_range]
  exact mul_le_mul_of_nonneg_right (levels_le s) hc

theorem combined (s : Scale T P) :
    smallCost T P + smallCost T P + 21*Real.log P * dyadCost T P ≤ largeCost T P := by
  have hp : 0 < P := zero_lt_one.trans s.pos
  have hll := scale_log s
  have hl : 0 ≤ Real.log P := zero_le_one.trans hll
  have hs : 0 ≤ sigma T := by unfold sigma; positivity
  have he : P ^ (-sigma T) ≤ P ^ (-sigma T / 2) :=
    Real.rpow_le_rpow_of_exponent_le s.pos.le (by linarith)
  let R := P * P ^ (-sigma T / 2) * (Real.log P)^4
  have hr : 0 ≤ R := by unfold R; positivity
  have h₁ : smallCost T P ≤ 2200 * R := by
    unfold smallCost R
    calc
      _ ≤ 2200 * P * P ^ (-sigma T / 2) * (Real.log P)^4 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left he (by positivity))
          (pow_le_pow_right₀ hll (by decide)) (by positivity) (by positivity)
      _ = _ := by ring
  have h₂ : 21*Real.log P * dyadCost T P = 21000000 * R := by unfold dyadCost R; ring
  have h₃ : largeCost T P = 10^8 * R := by unfold largeCost R; ring
  rw [h₂, h₃]
  linarith

theorem absorption (s : Scale T P) : largeCost T P ≤ P * eps T / 4 := by
  have hp : 0 < P := zero_lt_one.trans s.pos
  have ht : (1000000:ℝ) ≤ T := by exact_mod_cast s.large
  have ht₁ : (1:ℝ) ≤ T := by linarith
  have ht₀ : (0:ℝ) < T := zero_lt_one.trans_le ht₁
  have hl := scale_log s
  have hs : 0 ≤ sigma T := by unfold sigma; positivity
  have hk : 4 * (10:ℝ)^8 ≤ (T:ℝ)^50 := by
    calc
      _ ≤ (1000000:ℝ)^2 := by norm_num
      _ ≤ (T:ℝ)^2 := pow_le_pow_left₀ (by norm_num) ht _
      _ ≤ _ := pow_le_pow_right₀ ht₁ (by decide)
  have hb : 4*10^8*(T:ℝ)^50*(Real.log P)^4 ≤ P ^ (sigma T / 2) :=
    calc
      _ ≤ (T:ℝ)^50 * (T:ℝ)^50 * (Real.log P)^100 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity))
          (pow_le_pow_right₀ hl (by decide))
          (by positivity) (by positivity)
      _ = ((T:ℝ) * Real.log P)^100 := by rw [mul_pow, ← pow_add]
      _ ≤ _ := s.logs.le.trans (Real.rpow_le_rpow_of_exponent_le s.pos.le (by linarith))
  unfold largeCost eps
  rw [neg_div, Real.rpow_neg hp.le]
  have h₁ : 0 < P ^ (sigma T / 2) := Real.rpow_pos_of_pos hp _
  field_simp
  linarith

theorem lambda_bound (d : Data T P a b j l)
    (h : ∀ V : ℝ, vY P ≤ V → V ≤ 4 * P ^ (3/4:ℝ) →
      ‖dyad P V (wave P a b j l)‖ ≤ dyadCost T P) :
    ‖series P (wave P a b j l) Λ‖ ≤ P * eps T / 4 := by
  rw [split d.scale.pos.le]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_sub_le _ _).trans (add_le_add (first d) (second d)))
      (third d.scale _ h)).trans ((combined d.scale).trans (absorption d.scale)))

end Singmaster.Numeric.Vaughan
