module

public import Schedule.TowerLogSetup

/-!
# Bounding the length of the comparison by its binary scale
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Products Prices

variable {x : ℕ} [Fact (1000000000 ≤ x)] {s : Setup}

omit [Fact (1000000000 ≤ x)] in
theorem binary {a k i : ℕ} (hx : 2^42 ≤ x) (h : a ≤ 2^k) (hk : k ≤ 42*i) :
    L x a i := by
  apply h.trans
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left hx _

omit [Fact (1000000000 ≤ x)] in
theorem bits_shift {a : ℕ} (hx : x ≤ 2^42) (h : L (2^(x^10)) a 50) :
    bits a+26 ≤ 2^426 := by
  have h₂ : a ≤ 2^(x^10*50) := by rw [Nat.pow_mul]; exact h
  have hlog : Nat.log2 a ≤ x^10*50 := by
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · exact Nat.zero_le _
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (((Nat.le_log2 ha.ne').mp le_rfl).trans h₂)
  have h₁ : Nat.log2 a + 1 + 26 ≤ (2^42)^10 * 50 + 1 + 26 := by
    exact Nat.add_le_add_right (Nat.add_le_add_right (hlog.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _))) _) _
  exact h₁.trans (by decide +kernel)

namespace Compact

variable (h : Compact s) (hx : 2^42 ≤ x)
include h hx

omit [Fact (1000000000 ≤ x)] in
theorem depth : L x (2*s.depthV) 10 := by
  have hh : 2*s.depthV ≤ 2^419 :=
    (Nat.mul_le_mul_left _ h.depthMax).trans_eq (by decide +kernel)
  exact binary hx hh (by decide)

theorem size (i : ℕ) (hi : 10 ≤ i) : L (2^(x^i)) s.size 5 := by
  let y := 2^(x^i)
  have : Fact (1000000000 ≤ y) := large x i (by omega)
  have hd : L y s.D 1 := (binary hx h.D (by decide : 35 ≤ 42*2)).liftAt i (by omega)
  have he : L y s.e 1 := (binary hx h.e (by decide : 39 ≤ 42*2)).liftAt i (by omega)
  have hv : L y (4^s.depthV) 1 := by
    rw [show 4 = 2^2 by decide, ← Nat.pow_mul]
    exact (h.depth hx).expAt _ hi
  have ha := (lit y 900 (by decide)).join (((lit y 6 (by decide)).prod hd).join hv)
  have hm := (((lit y 8 (by decide)).prod ha).plus (lit y 2 (by decide))).join
    (((lit y 8 (by decide)).prod he).plus (lit y 2 (by decide)))
  exact hm.up _ (by decide)

omit [Fact (1000000000 ≤ x)] in
theorem P : L x (4^s.a) 2 :=
  binary hx ((Nat.pow_le_pow_right (by decide : 0 < 4) h.a).trans
    (show 4^23 ≤ 2^46 by decide)) (by decide)

omit [Fact (1000000000 ≤ x)] in
theorem Q : L x (4^s.d) 2 :=
  binary hx ((Nat.pow_le_pow_right (by decide : 0 < 4) h.d).trans
    (show 4^23 ≤ 2^46 by decide)) (by decide)

variable (hu : x ≤ 2^42)
include hu

theorem initialBits : bits s.initialRatio + 26 ≤ 2^426 := by
  let y := 2^(x^10)
  have : Fact (1000000000 ≤ y) := large x _ (by decide)
  have hr : L y s.size 5 := h.size hx _ (by decide)
  have he : L x s.e 2 := binary hx h.e (by decide)
  have hc : L x s.C 2 := binary hx h.C (by decide)
  have hd : L x s.D 2 := binary hx h.D (by decide)
  have hi : L y s.initialRatio 50 :=
    row hr (he.liftAt _ (by decide)) (lit y 1 (by decide)) (hc.liftAt _ (by decide))
      (hd.liftAt _ (by decide)) ((h.P hx).liftAt _ (by decide))
  exact bits_shift hu hi

theorem priceBound : price s.initialRatio (den s.d) s.x s.y ≤ 2^764 := by
  have hm := Nat.add_le_add h.charge (Nat.mul_le_mul h.width (h.initialBits hx hu))
  exact (Nat.mul_le_mul hm (Nat.pow_le_pow_left h.denominatorMax 2)).trans (by decide +kernel)

theorem total_blocks : 4^s.count * Prices.budget s.baseJ ≤ 2^777 := by
  let P := price s.initialRatio (den s.d) s.x s.y
  have hp : P ≤ 2^764 := h.priceBound hx hu
  have hlog : bits P ≤ 765 := by
    rcases Nat.eq_zero_or_pos P with h₀|h₀
    · rw [h₀]
      decide
    exact (Nat.log2_lt h₀.ne').mpr (hp.trans_lt (by decide +kernel))
  have hg : s.d + bits P + 4 ≤ 2^10 :=
    (Nat.add_le_add_right (Nat.add_le_add h.d hlog) _).trans (by decide)
  apply (selector_cost s.d P _).trans
  apply max_le
  · exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) h.d)
      h.budgetMax).trans (by decide +kernel)
  exact (Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.mul_le_mul hg hp)
    h.budgetMax)).trans (by decide +kernel)

theorem blocks : 4^s.count ≤ 2^777 :=
  (Nat.le_mul_of_pos_right _ (Prices.budget_pos _)).trans (h.total_blocks hx hu)

theorem letters : 100*((4 * 4^s.count)*Prices.budget s.baseJ) ≤ 2^786 := by
  rw [Nat.mul_assoc 4]
  exact (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left 4
    (h.total_blocks hx hu))).trans (by decide +kernel)

theorem extra : s.extra ≤ 2^787 := by
  unfold Setup.extra
  rw [h.pick]
  have hb : s.words ≤ 4^(100*((4 * 4^s.count)*Prices.budget s.baseJ)) :=
    Nat.pow_le_pow_left (by decide : 2 ≤ 4) _
  exact (Nat.add_le_add_right ((Nat.clog_le_of_le_pow hb).trans (h.letters hx hu))
    1).trans (by decide +kernel)

theorem inner : s.make.inner ≤ 2^789 :=
  (Nat.add_le_add h.depthMax (Nat.mul_le_mul_left 2 (h.extra hx hu))).trans (by decide +kernel)

theorem bankIndex :
    max (s.baseJ+s.gap+3+s.make.v+2*s.make.R)
      (Prices.aperture (s.baseJ+s.gap) + 2*s.make.packetIndex) ≤ 2^790 := by
  have hk : s.count ≤ 2^777 := (Nat.lt_pow_self (by decide : 1 < 4)).le.trans (h.blocks hx hu)
  have hp := Nat.add_le_add_right (Nat.add_le_add hk h.a) 1
  have hm := Nat.add_le_add_right (Nat.add_le_add h.baseMax h.gapMax) 3
  have hb := Nat.add_le_add (Nat.add_le_add hm h.depthMax) (Nat.mul_le_mul_left 2 (h.extra hx hu))
  have hr := Nat.add_le_add h.apertureMax (Nat.mul_le_mul_left 2 hp)
  exact max_le (hb.trans (by decide +kernel)) (hr.trans (by decide +kernel))

theorem sized : Sized (2^(x^19)) s := by
  have he : L x s.e 2 := binary hx h.e (by decide)
  have hc : L x s.C 2 := binary hx h.C (by decide)
  have hd : L x s.D 2 := binary hx h.D (by decide)
  have hl : L x s.scale 3 := binary hx h.scaleMax (by decide)
  have hb := binary hx (h.blocks hx hu) (by decide : 777 ≤ 42*19)
  have hm := binary hx (h.letters hx hu) (by decide : 786 ≤ 42*19)
  have hi : L x (2*s.make.inner) 19 := binary hx
    ((Nat.mul_le_mul_left 2 (h.inner hx hu)).trans (by decide +kernel : 2*2^789 ≤ 2^790))
    (by decide)
  have hk := binary hx ((Nat.mul_le_mul_left 2 (h.bankIndex hx hu)).trans
    (by decide +kernel : 2*2^790 ≤ 2^791)) (by decide : 791 ≤ 42*19)
  have hf {a : ℕ} (h₀ : L x (2*a) 19) : L (2^(x^19)) (4^a) 1 := by
    rw [show 4 = 2^2 by decide, ← Nat.pow_mul]
    exact h₀.exp
  exact ⟨hc.liftAt _ (by decide), hd.liftAt _ (by decide), he.liftAt _ (by decide),
    (h.P hx).liftAt _ (by decide), hb.liftAt _ (by decide), h.size hx _ (by decide),
    hl.liftAt _ (by decide), hm.expAt _ (by decide),
    hf hi, hf hk⟩

end Compact

end Singmaster.Numerals.Tower

