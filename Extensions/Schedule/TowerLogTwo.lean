module

public import Schedule.TowerLogNarrow
public import Schedule.TowerThree

/-!
# The numerical bound with the compressed eliminant
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Products Contact.Elimination Pair

variable {x B D U k m : ℕ}

theorem compact_costs [h : Fact (1000000000 ≤ x)] (hx : 2^42 ≤ x) (hu : x ≤ 2^42)
    (hLoss : ReducedLoss) (hA : contactBudget ≤ 3840000000) (hb : 2^(x^19*200) ≤ B) :
    Limits (arithmetic firstD firstU) B := by
  let z := 2^(x^19)
  have : Fact (1000000000 ≤ z) := large x _ (by decide)
  have hz : z^200 ≤ B := by unfold z; rw [← Nat.pow_mul]; exact hb
  have ha : L x contactBudget 1 := by
    rw [L,Nat.pow_one]
    exact hA.trans (Nat.le_trans (by decide) hx)
  exact ((compact_of hLoss hA).sized hx hu).limits (ha.liftAt _ (by decide)) hz

theorem compact_at (hk : 42 = k) (hm : k*19+8 ≤ m)
    (hLoss : ReducedLoss) (hA : contactBudget ≤ 3840000000) : Limits (parameters firstD firstU) (E 2 m) := by
  have : Fact (1000000000 ≤ 2^k) := baseFact (Nat.le_trans (by decide) hk.le)
  rw [← arithmetic_eq]
  apply compact_costs (Nat.pow_le_pow_right (by decide : 0 < 2) hk.le)
    (Nat.pow_le_pow_right (by decide) hk.ge) hLoss hA
  rw [← Nat.pow_mul 2 k]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left _ (by decide)

theorem cycle_small (hm : 31 ≤ m) :
    (2^(5000001*(E 2 m)))^11 ≤ E 3 (m+1) := by
  have hx : 55000011 ≤ E 2 m := calc
    _ ≤ 2^31 := by decide
    _ ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
    _ ≤ 2^(2^m) := Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le
  have h : 5000001*E 2 m * 11 ≤ E 2 (m+1) := calc
    _ ≤ 55000011 * E 2 m := by omega
    _ ≤ E 2 m * E 2 m := Nat.mul_le_mul_right _ hx
    _ = (2^(2^m))^2 := (Nat.pow_two _).symm
    _ = 2^(2^(m+1)) := by rw [← Nat.pow_mul, Nat.pow_succ 2 m]
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem at_small_level (hm : 31 ≤ m) (h : Limits (parameters D U) (E 2 m))
    (hd : 6*contactBudget+6 ≤ D) (hu : totalBudget contactBudget D ≤ U)
    (hc : WidthCertificate) (t : ℕ) : (countedPairs t).ncard ≤ E 3 (m+1) := by
  let B := E 2 m
  let K := 2^(5000001*B)
  have h₁ : 2147483648 ≤ B := calc
    _ = 2^31 := by decide
    _ ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
    _ ≤ 2^(2^m) := Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le
  have h₂ := double_mono ((show 5000000*5 ≤ 2^31 by decide).trans
    (Nat.pow_le_pow_right (by decide) hm))
  have hv : 2^B ≤ K := Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 5000001))
  have hb : 2^(5000000*B)*B ≤ K := calc
    _ ≤ 2^(5000000*B)*2^B := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = K := by unfold K; rw [← Nat.pow_add, show 5000000*B+B = 5000001*B by ring]
  have hbk := Nat.lt_two_pow_self.le.trans hv
  exact (count_three h hd hu hc (h₁.trans hbk) hb (h₂.trans hv) hv t).trans (cycle_small hm)

theorem round_two {X Y : ℕ} (h : X ≤ E 3 k) (hk : 2^k ≤ Y) : X ≤ E 2 Y :=
  h.trans (double_mono hk)

theorem two (hLoss : ReducedLoss) (hA : contactBudget ≤ 3840000000) (hc : WidthCertificate) (t : ℕ) :
    (countedPairs t).ncard ≤ E 2 (10^250) :=
  round_two (at_small_level (m := 806) (by decide)
    (compact_at (k := 42) (by decide) (by decide) hLoss hA) le_rfl le_rfl hc t) (by decide +kernel)


end Singmaster.Numerals.Tower


