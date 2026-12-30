module

public import Schedule.TowerPreparation

/-!
# Bounding the row ratio, word length and final transport depth
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Products Prices

variable {x : ℕ} [Fact (1000000000 ≤ x)] {s : Setup}

theorem row {r e b C D P : ℕ} (hr : L x r 5) (he : L x e 1)
    (hb : L x b 1) (hc : L x C 1) (hd : L x D 1) (hp : L x P 1) :
    L x (rowConstant r e b C D P) 50 := by
  have hk := (((hd.plus hc).plus (lit x 3 (by decide))).prod hb).prod hp
  exact ((((lit x 65536 (by decide)).prod ((hr.plus (lit x 1 (by decide))).power 2)).prod
    (he.power 2)).prod (hk.power 4)).up _ (by decide)

namespace Initial

variable (h : Initial x s)
include h

theorem size (i : ℕ) (hi : 26401 ≤ i) : L (2^(x^i)) s.size 5 := by
  let y := 2^(x^i)
  have : Fact (1000000000 ≤ y) := large x i (by omega)
  have hd : L y s.D 1 := h.D.liftAt i (by omega)
  have he : L y s.e 1 := h.e.liftAt i (by omega)
  have hv : L y (4^s.depthV) 1 := h.depth.fourAt i hi
  have ha := (lit y 900 (by decide)).join (((lit y 6 (by decide)).prod hd).join hv)
  have hm := (((lit y 8 (by decide)).prod ha).plus (lit y 2 (by decide))).join
    (((lit y 8 (by decide)).prod he).plus (lit y 2 (by decide)))
  exact hm.up _ (by decide)

theorem initialBits : L x (bits s.initialRatio) 26502 := by
  let y := 2^(x^26500)
  have : Fact (1000000000 ≤ y) := large x _ (by decide)
  have hr : L y s.size 5 := h.size _ (by decide)
  have hi : L y s.initialRatio 50 :=
    row hr (h.e.liftAt _ (by decide)) (lit y 1 (by decide)) (h.C.liftAt _ (by decide))
      (h.D.liftAt _ (by decide)) (h.P.liftAt _ (by decide))
  exact L.smallBits (x := x) (i := 26500) hi (by decide)

theorem priceBound : L x (price s.initialRatio (den s.d) s.x s.y) 31800 := by
  have hl := h.cost.plus (h.width.prod (h.initialBits.plus (lit x 26 (by decide))))
  exact (hl.prod (h.denominator.power 2)).up _ (by decide)

theorem blocks : L x (4^s.count) 64000 := by
  have hg := (h.Q.plain.plus h.priceBound.logbits).plus (lit x 4 (by decide))
  have hp := (lit x 4 (by decide)).prod ((hg.prod h.priceBound).plus h.budget)
  have hw := ((h.Q.prod h.budget).join hp).up 64000 (by decide)
  exact hw.below ((Nat.le_mul_of_pos_right _ (Prices.budget_pos _)).trans
    (selector_cost _ _ _))

theorem letters : L x (100*((4 * 4^s.count)*Prices.budget s.baseJ)) 89400 :=
  ((lit x 100 (by decide)).prod
    (((lit x 4 (by decide)).prod h.blocks).prod h.budget)).up _ (by decide)

theorem extra : L x s.extra 89401 := by
  unfold Setup.extra
  rw [h.pick]
  have hb : s.words ≤ 4^(100*((4 * 4^s.count)*Prices.budget s.baseJ)) :=
    Nat.pow_le_pow_left (by decide : 2 ≤ 4) _
  exact (h.letters.below (Nat.clog_le_of_le_pow hb)).plus (lit x 1 (by decide))

theorem inner : L x s.make.inner 89500 :=
  (h.depth.plus ((lit x 2 (by decide)).prod h.extra)).up _ (by decide)

theorem bankIndex :
    L x (max (s.baseJ+s.gap+3+s.make.v+2*s.make.R)
      (Prices.aperture (s.baseJ+s.gap) + 2*s.make.packetIndex)) 89500 := by
  have hp := (h.blocks.plain.plus h.P.plain).plus (lit x 1 (by decide))
  have hb := (((h.base.plain.plus h.gap.plain).plus (lit x 3 (by decide))).plus
    h.depth).plus ((lit x 2 (by decide)).prod h.extra)
  have hr := h.aperture.plus ((lit x 2 (by decide)).prod hp)
  exact (hb.join hr).up _ (by decide)

end Initial

end Singmaster.Numerals.Tower

