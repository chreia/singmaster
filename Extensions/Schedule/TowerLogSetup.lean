module

public import Schedule.TowerSplit

/-!
# Arithmetic parameters after determinant elimination
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Products Prices Hermite Packet Pair Contact.Elimination

def ReducedLoss : Prop := ∀ L : ℕ, fixedLoss L ≤
  max (2*L) (Nat.clog 2 (passLoss (lossConst L 1)*dimConst L 1))

structure Compact (s : Setup) : Prop where
  C : s.C ≤ 2^40
  D : s.D ≤ 2^35
  e : s.e ≤ 2^39
  a : s.a ≤ 23
  d : s.d ≤ 23
  width : s.x ≤ 2^73
  charge : s.y ≤ 2^116
  scaleMax : s.scale ≤ 2^88
  pick : s.pick = Nat.clog 4
  reducedLoss : ReducedLoss

theorem compact_setup (hz : ReducedLoss) {D U : ℕ} (hD : D ≤ 23040000006) (hU : U ≤ 184320300794) :
    Compact (arithmetic D U) := by
  have hd : D+382 ≤ 2^35 := by omega
  have he : 2*U+1 ≤ 2^39 := by omega
  have hC : channel D U ≤ 810000000000 := by
    calc
      _ ≤ 4*184320300794 + 2*2^35 + 8 := by unfold channel; gcongr
      _ ≤ _ := by decide +kernel
  have hc : channel D U ≤ 2^40 := hC.trans (by decide)
  have hp : 80*(channel D U+1) ≤ 4^23 := by omega
  have hq : 40*(channel D U+(D+382)+1) ≤ 4^23 := by omega
  have ha : (arithmetic D U).a ≤ 23 := Nat.clog_le_of_le_pow hp
  have hf : (arithmetic D U).d ≤ 23 := Nat.clog_le_of_le_pow hq
  have hw : width D U ≤ 2^73 := by
    have ht := Nat.pow_le_pow_right (by decide +kernel : 0 < 4) (Nat.add_le_add_right hf 12)
    change 6+4*4^((arithmetic D U).d+12) ≤ 2^73
    omega
  have hk : charge D U ≤ 2^116 := by
    calc
      _ ≤ 2*2^73 + (2+10*2^35)*(2*2^73+1) := by unfold charge; gcongr
      _ ≤ _ := by decide +kernel
  have hscale : (arithmetic D U).scale ≤ 2^88 := by
    change 1+4*4^(arithmetic D U).a*channel D U ≤ 2^88
    calc
      _ ≤ 1+4*4^23*810000000000 := by gcongr
      _ ≤ _ := by decide +kernel
  exact ⟨hc,hd,he,ha,hf,hw,hk,hscale,rfl,hz⟩

theorem compact_of (hz : ReducedLoss) {a : ℕ} (h : a ≤ 3840000000) :
    Compact (arithmetic (6*a+6) (totalBudget a (6*a+6))) := by
  apply compact_setup hz
  · omega
  rw [totalBudget_eq]
  omega

namespace Compact

variable {s : Setup} (h : Compact s)
include h

theorem gapMax : s.gap ≤ 35 := Nat.add_le_add_right h.d 12

theorem denominatorMax : den s.d ≤ 2^132 := by
  calc
    _ ≤ den 23 := by unfold den; have := h.d; gcongr
    _ ≤ _ := by decide +kernel

theorem dimBits : bits (dimConst s.scale 1) ≤ 553 := by
  have hm : dimConst s.scale 1 ≤ dimConst (2^88) 1 := by
    unfold dimConst
    have := h.scaleMax
    gcongr
  have hp : 0 < dimConst s.scale 1 := by unfold dimConst; positivity
  exact (Nat.log2_lt hp.ne').mpr (hm.trans_lt (by decide +kernel))

set_option exponentiation.threshold 1200 in
theorem lossMax : fixedLoss s.scale ≤ 4^172 := by
  apply (h.reducedLoss s.scale).trans
  refine max_le ((Nat.mul_le_mul_left 2 h.scaleMax).trans (by decide +kernel)) ?_
  apply Nat.clog_le_of_le_pow
  have hm : passLoss (lossConst s.scale 1) * dimConst s.scale 1 ≤ 2^1101 := by
    calc
      _ ≤ passLoss (lossConst (2^88) 1) * dimConst (2^88) 1 := by
        unfold passLoss middleLoss pathLoss repairLoss lossConst dimConst
        have := h.scaleMax
        gcongr
      _ ≤ _ := by decide +kernel
  exact hm.trans (Nat.pow_le_pow_right (by decide) (by decide +kernel))

set_option exponentiation.threshold 600 in
theorem baseMax : s.baseJ ≤ 173 := by
  have h₁ : 2*fixedLoss s.scale ≤ 4^173 := by
    exact (Nat.mul_le_mul_left _ h.lossMax).trans (by decide +kernel)
  have h₂ : 2*(32768*4^s.d) ≤ 4^173 := by
    calc
      _ ≤ 2*(32768*4^23) := by have := h.d; gcongr
      _ ≤ _ := by decide +kernel
  have h₃ : (2+2*4^(s.d+12))*bits (dimConst s.scale 1)*(den s.d)^2 ≤ 4^173 := by
    have hg : s.d+12 ≤ 35 := h.gapMax
    have hd := h.dimBits
    have he := h.denominatorMax
    calc
      _ ≤ (2+2*4^35)*553*(2^132)^2 := by gcongr
      _ ≤ _ := by decide +kernel
  rw [Setup.baseJ, h.pick]
  exact Nat.clog_le_of_le_pow (b := 4) (y := 173) (max_le h₁ (max_le h₂ h₃))

theorem apertureMax : Prices.aperture (s.baseJ+s.gap) ≤ 2^417 := by
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide +kernel : 0 < 4)
    (Nat.add_le_add h.baseMax h.gapMax))).trans (by decide +kernel)

set_option exponentiation.threshold 600 in
theorem budgetMax : Prices.budget s.baseJ ≤ 2^355 := by
  have hb : Prices.budget s.baseJ ≤ Prices.budget 173 := by
    rw [Prices.budget_eq, Prices.budget_eq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 4) h.baseMax))
  exact hb.trans (by decide +kernel)

theorem depthMax : s.depthV ≤ 2^418 := by
  let c := 400 * (260000*s.scale)
  let a := Prices.aperture (s.baseJ+s.gap)
  have hc : c ≤ 2^118 := by
    exact (Nat.mul_le_mul_left 400 (Nat.mul_le_mul_left 260000 h.scaleMax)).trans (by decide +kernel)
  have ha : a ≤ 2^417 := h.apertureMax
  have hh : c * 2^a ≤ 4^(c+a) := calc
    _ ≤ 2^c * 2^a := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(c+a) := (Nat.pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by decide +kernel) _
  rw [depthV, h.pick, transportCost, ← Nat.mul_assoc]
  exact (Nat.clog_le_of_le_pow hh).trans ((Nat.add_le_add hc ha).trans (by decide +kernel))

end Compact

end Singmaster.Numerals.Tower


