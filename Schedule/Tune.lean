module

public import Schedule.Fixed

/-!
# Calibration of the arithmetic comparison

Taking the base level 69 and the horizontal level 15 fixes the
interpolation budget and the loss from the nine comparison sites.
-/

@[expose] public section
namespace Singmaster.Numerals.Setup

open Products Final Prices Contact.Elimination Pair

/-- The two comparison charges at precisions one half and one over ten D. -/
noncomputable def compareCost (D : ℕ) (W : ℝ) : ℝ :=
  2*W + (W * Real.log 4 + 1) / (1/2) + (W * Real.log 4 + 1) / xi D

/-- A geometric estimate with the width and charge retained explicitly. -/
def WidthCertificate : Prop :=
  ∀ (D g : ℕ) (τ : ℝ), 0 < D → 0 < τ → τ ≤ 1 →
    ∃ W : ℝ, 0 ≤ W ∧ W ≤ 6 + 2 * horizontal g ∧
      Contradiction D g τ W (compareCost D W)

end Singmaster.Numerals.Setup

namespace Singmaster.Numerals.Direct
open Real Products Effective Prices Packet Hermite Final Decoder Pair Contact.Elimination

def ReducedLoss : Prop := ∀ L, fixedLoss L ≤
  max (2*L) (Nat.clog 2 (passLoss (lossConst L 1)*dimConst L 1))

def denominator : ℕ := 2400 * 4^6 * (4^15 + 302)
noncomputable def tau : ℝ := 1 / (denominator:ℝ)

theorem calibration : Calibration (fraction (4^6)) 15 tau := by
  constructor <;> norm_num [fraction, saving, finalRate, rate, factor, tau, denominator]

theorem charges {W : ℝ} (hW : 0 ≤ W) (hw : W ≤ 6 + 2 * horizontal 15) :
    W ≤ (↑((2^32+6) : ℕ) : ℝ) ∧
    Setup.compareCost 2299 W ≤ (↑(2^72 : ℕ) : ℝ) := by
  have hw' : W ≤ (↑((2^32+6) : ℕ) : ℝ) := hw.trans (by norm_num [horizontal, factor])
  refine ⟨hw', ?_⟩
  have h₄ : log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hu := mul_le_mul_of_nonneg_left h₄ hW
  unfold Setup.compareCost xi
  push_cast at *
  norm_num
  linarith only [hw',hu]

namespace Fixed

variable {s : Plan} (h : Fixed s) {W K : ℝ}
include h

theorem base (hLoss : ReducedLoss) : BaseScale (fraction (4^6)) tau 15
    (fixedLoss s.channelCost) 69 (log (dimConst s.channelCost 1)) := by
  have hL : fixedLoss s.channelCost ≤ 2^52 := by
    apply (hLoss _).trans
    rw [Plan.channelCost,Plan.P,h.j,h.C]
    refine max_le (by decide +kernel) (Nat.clog_le_of_le_pow ?_)
    exact Nat.le_trans (m:=2^1101) (by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by decide +kernel))
  have hL' : (fixedLoss s.channelCost:ℝ) ≤ 2^52 := by exact_mod_cast hL
  refine ⟨(Nat.mul_le_mul_left _ hL).trans (by decide +kernel), ?_, ?_, ?_, ?_, ?_⟩
  · apply le_trans _ (sub_le_sub_left hL' _)
    norm_num [rate,budget_eq,aperture]
  · apply le_trans _ (sub_le_sub_left hL' _)
    norm_num [fraction, finalRate, saving, rate,budget_eq,aperture]
  · apply (log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))).trans
    norm_num [saving,rate,fraction,budget_eq,aperture]
  · exact log_two_le_one.trans (by norm_num [budget_eq,aperture])
  · have hd : log (dimConst s.channelCost 1) ≤ (↑(196:ℕ) : ℝ) := by
      apply log_of_bits (i:=250) (by unfold dimConst; positivity) _ (by decide)
      rw [Plan.channelCost,Plan.P,h.j,h.C]
      decide +kernel
    apply (mul_le_mul_of_nonneg_left hd
      (by linarith [horizontal_pos 15] : 0 ≤ 2+horizontal 15)).trans
    norm_num [horizontal,factor,tau,denominator,budget_eq,aperture]

theorem tune (hLoss : ReducedLoss) (hW : 0 ≤ W)
    (hw : W ≤ (↑((2^32+6) : ℕ) : ℝ)) (hk : K ≤ (↑(2^72 : ℕ) : ℝ)) :
    Tuned s 69 15 tau W K := by
  refine ⟨?_, ?_, h.cost, ?_, ?_, h.words, ?_⟩
  · rw [Plan.Q, h.d]
    exact calibration
  · rw [Plan.Q, h.d]
    exact h.base hLoss
  · rw [Plan.channels,Plan.blocks,h.n]
    exact h.m
  · rw [h.R]; decide +kernel
  have hu : log s.ratio + momentLoss + log 3 ≤ (↑(7*2^167 + 62 : ℕ) : ℝ) := by
    have h₀ := h.logarithm
    unfold momentLoss
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [h₀, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  apply lt_of_le_of_lt (add_le_add hk ((mul_le_mul_of_nonneg_left hu hW).trans
    (mul_le_mul_of_nonneg_right hw (by positivity))))
  rw [Plan.channels, Plan.blocks,h.n,tau,one_div,inv_pow,inv_mul_eq_div,← mul_div_assoc]
  have hden : 0 < (denominator : ℝ) := Nat.cast_pos.mpr (by decide)
  apply (lt_div_iff₀ (by positivity)).mpr
  exact_mod_cast (show (2^72 + (2^32+6)*(7*2^167+62))*denominator^2 <
    2*((4*4^80)*Prices.budget 69) by decide +kernel)

theorem tuned (hLoss : ReducedLoss) (hc : Setup.WidthCertificate) :
    ∃ W K : ℝ, Tuned s 69 15 tau W K ∧
      Contradiction s.D 15 tau W K := by
  have hτ := calibration
  obtain ⟨W,hW,hw,hbad⟩ := hc 2299 15 _ (by decide) hτ.ordinate hτ.small
  obtain ⟨hw',hk⟩ := charges hW hw
  exact ⟨W,_,h.tune hLoss hW hw' hk, h.D.symm ▸ hbad⟩

end Fixed
end Singmaster.Numerals.Direct
