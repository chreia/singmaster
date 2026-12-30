module

public import Schedule.TowerBound
public import Pascal.Numeric.Main

/-!
# A bound by four iterated powers of two

The modulus estimate needs a lower bound on the binary length of the
entry. The other thresholds control the width and the exponent separating
the two regions of the triangle. At smaller binary lengths, the elementary
bound by twice the binary length suffices.
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Products Final Decoder Effective Contact.Elimination Pair Prices

structure Limits (s : Setup) (B : ℕ) : Prop where
  large : 1000 ≤ B
  contact : 2500*contactBudget ≤ B
  windows : 2*s.make.r ≤ B
  coordinates : 5*(2*helperExponent 12 s.make.e s.make.helper)^2 ≤ B
  bank : s.make.bankThreshold s.baseJ s.gap ≤ B
  expense : s.make.expenseFloor ≤ B
  height : heightFloor s.make ≤ B

variable {s : Setup} {B D U t i y x : ℕ}

theorem under [Fact (1000000000 ≤ y)] {a : ℕ} (h : L y a i) (hi : i ≤ 200)
    (hb : y^200 ≤ B) : a ≤ B := (h.up 200 hi).trans hb

theorem Sized.limits [Fact (1000000000 ≤ y)] (h : Sized y s)
    (hA : L y contactBudget 1) (hb : y^200 ≤ B) : Limits s B := by
  exact ⟨under (lit y 1000 (by decide)) (by decide) hb,
    under ((lit y 2500 (by decide)).prod hA) (by decide) hb,
    under ((lit y 2 (by decide)).prod h.r) (by decide) hb,
    under h.helperCap (by decide) hb,
    under h.bankCeiling (by decide) hb,
    under h.expense (by decide) hb,
    Nat.le_trans h.height hb⟩

theorem costs [h : Fact (1000000000 ≤ x)] (hA : L x contactBudget 1025)
    (hb : 2^(x^90001) ≤ B) : Limits (arithmetic firstD firstU) B := by
  let z := 2^(x^90000)
  have : Fact (1000000000 ≤ z) := large x _ (by decide)
  have hz : z^200 ≤ B := (Nat.pow_le_pow_right (x0 (x := z))
    (by decide : 200 ≤ 201)).trans ((power_margin x 90000 90001
      (Nat.le_trans (by decide) h.out) (by decide)).trans hb)
  exact (initial hA).sized.limits (hA.liftAt _ (by decide)) hz

theorem costsAt {k m : ℕ} (hk : 30 ≤ k) (hm : k*90001 ≤ m)
    (hA : L (2^k) contactBudget 1025) : Limits (parameters firstD firstU) (E 2 m) := by
  have : Fact (1000000000 ≤ 2^k) := baseFact hk
  rw [← arithmetic_eq]
  apply costs hA
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hm)

theorem limits : Limits (parameters firstD firstU) (E 2 999999999) :=
  costsAt (k := 10000) (by decide) (by decide)
    (contactBase (a := 960000000) (n := 2) (by decide) (by decide) (by decide))

theorem smallCount (ht : bits t ≤ 2^B) : (countedPairs t).ncard ≤ capOf B := by
  have h : Nat.log2 t ≤ 2^(2^(5000000*B)) :=
    (Nat.le_succ _).trans (ht.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_left B (by decide : 0 < 5000000)).trans Nat.lt_two_pow_self.le)))
  exact (solutions_ncard_le_log2 t).trans (Nat.mul_le_mul_left 2
    ((h.trans (Nat.le_add_right _ 2)).trans
      ((Nat.le_add_left _ B).trans (Nat.le_add_right _ ((B+1)^2)))))

theorem farCount (h : Limits s B) (hd : 6*contactBudget + 6 ≤ D)
    (hc : Compatible s.make D (totalBudget contactBudget D))
    {W K : ℝ} (hW : 0 ≤ W) (hw : W ≤ s.x) (hk : K ≤ s.y)
    (hbad : Contradiction s.D s.gap (level s.d) W K)
    (ht : B ≤ bits t) : (sparsePairs t B).card ≤ (B+1)^2 := by
  have ready := ready_native (h.height.trans ht)
  have hl : 5 ≤ B := Nat.le_trans (by decide) h.large
  refine sparse_card_le t B hl ?_
  intro n N k m h₁ h₂ hm hmm hf hf'
  by_contra hn
  have hh : B ≤ bits t := hm.trans (h₁.index_le_log2.trans (Nat.le_succ _))
  have hr := h.windows
  have pre := Effective.prepare h₁ h₂ hmm.le (by omega) (by omega) h.windows h.coordinates
    hf.le hf'.le ready
  have z := s.tune hW hw hk
  exact hbad (h := h₁) (h' := h₂) (j := s.baseJ) rfl
    ⟨z,hmm,pre,z.bank pre (h.bank.trans hh), h.expense.trans hh,
      hc.available ready (known_windows h.large h.contact hd h₁ h₂ hm hmm hn) hmm.le⟩

theorem splitCount (h : Limits (parameters D U) B) (hd : 6*contactBudget+6 ≤ D)
    (hu : totalBudget contactBudget D ≤ U) (hc : WidthCertificate) (t : ℕ) :
    (countedPairs t).ncard ≤ capOf B := by
  rcases le_total (bits t) (2^B) with ht | ht
  · exact smallCount ht
  obtain ⟨W,K,hW,hw,hk,hbad⟩ := schedule hc D U
  have hC : 4*totalBudget contactBudget D + 2*(D+382) + 8 ≤ channel D U :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _) _
  have he : 2*totalBudget contactBudget D ≤ 2*U+1 :=
    (Nat.mul_le_mul_left _ hu).trans (Nat.le_succ _)
  have hfar := farCount h hd ⟨rfl,hC,he⟩ hW hw hk hbad (Nat.lt_two_pow_self.le.trans ht)
  have hB : 0 < B := Nat.lt_of_lt_of_le (by decide) h.large
  exact (solutions_ncard_le t).trans (Nat.mul_le_mul_left 2
    ((left_card_cover t B).trans (Nat.add_le_add
      (Nat.add_le_add_left (Numeric.finite_interior hB t) _) hfar)))

theorem finishFour {m : ℕ} (hm : 5000003 ≤ m) :
    capOf (E 2 m) ≤ E 4 (m+1) := by
  have hx := hm.trans (lower m 2)
  have h : 5000000 * E 2 m + 3 ≤ E 2 (m+1) := calc
    _ ≤ 5000003 * E 2 m := by omega
    _ ≤ E 2 m * E 2 m := Nat.mul_le_mul_right _ hx
    _ = (2^(2^m))^2 := (Nat.pow_two _).symm
    _ = 2^(2^(m+1)) := by rw [← Nat.pow_mul, Nat.pow_succ 2 m]
  exact (simple _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h))

theorem four (hc : WidthCertificate) (t : ℕ) :
    (countedPairs t).ncard ≤ E 4 1000000000 :=
  (splitCount limits le_rfl le_rfl hc t).trans
    (finishFour (m := 999999999) (by decide))

end Singmaster.Numerals.Tower
