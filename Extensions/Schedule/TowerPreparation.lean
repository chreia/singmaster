module

public import Schedule.TowerAlgebra
public import Pascal.Pair.Quotient

/-!
# Polynomial bounds for the contact and transport parameters
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Products Prices Hermite Packet Pair Contact.Elimination

structure Initial (x : ℕ) (s : Setup) : Prop where
  C : L x s.C 1040
  D : L x s.D 1040
  e : L x s.e 1040
  P : L x (4^s.a) 1050
  Q : L x (4^s.d) 1050
  width : L x s.x 1060
  cost : L x s.y 2120
  pick : s.pick = Nat.clog 4

variable {x : ℕ} [Fact (1000000000 ≤ x)] {s : Setup}

theorem prepare {D U : ℕ} (hD : L x D 1027) (hU : L x U 1030) :
    Initial x (arithmetic D U) := by
  have hd : L x (D+382) 1028 := hD.plus (lit x 382 (by decide))
  have hc : L x (channel D U) 1040 :=
    ((((lit x 4 (by decide)).prod hU).plus
      ((lit x 2 (by decide)).prod hd)).plus (lit x 8 (by decide))).up 1040 (by decide)
  have ha := ((lit x 80 (by decide)).prod (hc.plus (lit x 1 (by decide)))).rounded
  have hg := ((lit x 40 (by decide)).prod ((hc.plus hd).plus (lit x 1 (by decide)))).rounded
  have hw : L x (width D U) 1060 := by
    unfold width
    rw [Nat.pow_add]
    exact ((lit x 6 (by decide)).plus ((lit x 4 (by decide)).prod
      (hg.prod (lit x (4^12) (by decide))))).up 1060 (by decide)
  have hk : L x (charge D U) 2120 :=
    (((lit x 2 (by decide)).prod hw).plus
      (((lit x 2 (by decide)).plus ((lit x 10 (by decide)).prod hd)).prod
        (((lit x 2 (by decide)).prod hw).plus (lit x 1 (by decide))))).up 2120 (by decide)
  exact ⟨hc, hd.up _ (by decide), (((lit x 2 (by decide)).prod hU).plus
    (lit x 1 (by decide))).up _ (by decide), ha.up _ (by decide), hg.up _ (by decide),
    hw, hk, rfl⟩

theorem initial (hA : L x contactBudget 1025) :
    Initial x (arithmetic firstD firstU) := by
  have hD : L x firstD 1027 := ((lit x 6 (by decide)).prod hA).plus (lit x 6 (by decide))
  have hU : L x firstU 1030 := by
    change L x (totalBudget contactBudget firstD) 1030
    rw [totalBudget_eq]
    exact ((((lit x 18 (by decide)).prod hA).plus
      ((lit x 5 (by decide)).prod hD)).plus (lit x 300764 (by decide))).up 1030 (by decide)
  exact prepare hD hU

namespace Initial

variable (h : Initial x s)
include h

theorem scale : L x s.scale 2100 :=
  ((lit x 1 (by decide)).plus
    (((lit x 4 (by decide)).prod h.P).prod h.C)).up 2100 (by decide)

theorem dim : L x (dimConst s.scale 1) 12620 :=
  ((((lit x 6 (by decide)).prod (lit x 1 (by decide))).prod
    (h.scale.plus (lit x 1 (by decide)))).power 6).up 12620 (by decide)

theorem loss : L x (fixedLoss s.scale) 25260 := by
  have hc : L x (lossConst s.scale 1) 12622 :=
    (lit x 1 (by decide)).plus ((lit x 2 (by decide)).prod h.dim)
  have hp : L x (pathLoss (lossConst s.scale 1)) 12625 :=
    (lit x 16 (by decide)).prod (((lit x 10 (by decide)).prod hc).plus
      (lit x 528 (by decide)))
  have hr : L x (repairLoss (lossConst s.scale 1)) 12624 :=
    ((lit x 6 (by decide)).prod hc).plus (lit x 96 (by decide))
  have hm : L x (middleLoss (lossConst s.scale 1)) 12630 :=
    (((lit x 2 (by decide)).prod (hp.plus ((lit x 176 (by decide)).prod hr))).plus
      ((lit x 2 (by decide)).plus hr)).up _ (by decide)
  have hf := ((lit x 2 (by decide)).prod (hp.plus (lit x 8 (by decide)))).plus hm
  have hlog := (hf.prod h.dim).below
    (Nat.clog_le_of_le_pow (b := 2) Nat.lt_two_pow_self.le)
  exact (((lit x 2 (by decide)).prod h.scale).join hlog).up 25260 (by decide)

theorem gap : L x (4^s.gap) 1051 := by
  rw [Setup.gap, Nat.pow_add]
  exact h.Q.prod (lit x (4^12) (by decide))

theorem denominator : L x (den s.d) 2110 :=
  (((lit x 32768 (by decide)).prod h.Q).prod
    (h.gap.plus (lit x 302 (by decide)))).up 2110 (by decide)

theorem base : L x (4^s.baseJ) 25300 := by
  have h₁ := (lit x 2 (by decide)).prod h.loss
  have h₂ := (lit x 2 (by decide)).prod ((lit x 32768 (by decide)).prod h.Q)
  have h₃ := (((lit x 2 (by decide)).plus ((lit x 2 (by decide)).prod h.gap)).prod
    h.dim.logbits).prod (h.denominator.power 2)
  rw [Setup.baseJ, h.pick]
  exact (h₁.join (h₂.join h₃)).rounded.up 25300 (by decide)

theorem aperture : L x (Prices.aperture (s.baseJ+s.gap)) 26352 := by
  rw [Prices.aperture, Nat.pow_add]
  exact (lit x 2 (by decide)).prod (h.base.prod h.gap)

theorem budget : L x (Prices.budget s.baseJ) 25310 := by
  have hb := (lit x 8 (by decide)).prod ((lit x 4 (by decide)).prod
    ((lit x 8 (by decide)).prod ((lit x 2 (by decide)).prod h.base)))
  exact hb.up _ (by decide)

theorem depth : L x s.depthV 26400 := by
  let c := 400 * (260000*s.scale)
  let a := Prices.aperture (s.baseJ+s.gap)
  have hc : L x c 2102 :=
    (lit x 400 (by decide)).prod ((lit x 260000 (by decide)).prod h.scale)
  have ha : L x a 26352 := h.aperture
  have hh : c * 2^a ≤ 4^(c+a) := calc
    _ ≤ 2^c * 2^a := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(c+a) := (Nat.pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  rw [depthV, h.pick, transportCost, ← Nat.mul_assoc]
  exact ((hc.plus ha).below (Nat.clog_le_of_le_pow hh)).up _ (by decide)

end Initial

end Singmaster.Numerals.Tower

