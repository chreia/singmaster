module

public import Schedule.TowerSplit
public import Schedule.TowerInterior

/-!
# A three-level power tower for all entries

The elementary overlap bound controls the interval between the fifth-power
curve and the separation exponent up to the analytic cutoff. Beyond that
cutoff the power gap allows at most two more positions.
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Products Final Decoder Effective Contact.Elimination Pair Prices

variable {B D U K m t : ℕ}

theorem count_sum (hk : 2147483648 ≤ K) (hb : B+1 ≤ K) :
    2*(B+(K+(K+2)+K^10+2)+(B+1)^2) ≤ K^11 := by
  have h₁ : K ≤ K^10 := Nat.le_self_pow (by decide) _
  have h₂ : (B+1)^2 ≤ K^10 := (Nat.pow_le_pow_left hb 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have h₃ := Nat.mul_le_mul_left (K^10) (show 20 ≤ K by omega)
  rw [Nat.pow_succ K 10]
  omega

theorem count_of_gap {u : ℕ} (h : Limits (parameters D U) B) (hd : 6*contactBudget+6 ≤ D)
    (hu : totalBudget contactBudget D ≤ U) (hc : WidthCertificate)
    (hk : 2147483648 ≤ K) (hb : u*B ≤ K)
    (hBK : B+1 ≤ K) (t : ℕ) (hgap : Numeric.Nearby.PairGap t B (2^u))
    (h₅ : ((leftPairs t).filter fun p => p.1 ≤ p.2^5).card ≤ K+2) :
    (countedPairs t).ncard ≤ K^11 := by
  have conclude := count_sum hk hBK
  rcases le_total (bits t) B with ht | ht
  · have ht' : Nat.log2 t ≤ K := (Nat.le_succ _).trans (ht.trans ((Nat.le_succ B).trans hBK))
    exact (solutions_ncard_le_log2 t).trans ((Nat.mul_le_mul_left 2
      (ht'.trans (show K ≤ B+(K+(K+2)+K^10+2)+(B+1)^2 by clear h₅; omega))).trans conclude)
  obtain ⟨W,Z,hW,hw,hz,hbad⟩ := schedule hc D U
  have hC : 4*totalBudget contactBudget D + 2*(D+382) + 8 ≤ channel D U :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _) _
  have he : 2*totalBudget contactBudget D ≤ 2*U+1 :=
    (Nat.mul_le_mul_left _ hu).trans (Nat.le_succ _)
  have hfar := farCount h hd ⟨rfl,hC,he⟩ hW hw hz hbad ht
  apply le_trans _ conclude
  exact (solutions_ncard_le t).trans (Nat.mul_le_mul_left 2
    ((left_card_cover t B).trans (Nat.add_le_add
      (Nat.add_le_add_left (Overlap.interior_of_gap hk hb t hgap h₅) _) hfar)))

theorem count_three (h : Limits (parameters D U) B) (hd : 6*contactBudget+6 ≤ D)
    (hu : totalBudget contactBudget D ≤ U) (hc : WidthCertificate)
    (hk : 2147483648 ≤ K) (hb : 2^(5000000*B)*B ≤ K) (h₅ : 2^(2^(5000000*5)) ≤ K)
    (hv : 2^B ≤ K) (t : ℕ) :
    (countedPairs t).ncard ≤ K^11 := by
  have hB : 0 < B := Nat.lt_of_lt_of_le (by decide) h.large
  exact count_of_gap h hd hu hc hk hb (Nat.lt_two_pow_self.trans_le hv) t
    (Numeric.interior_pair_gap Numeric.power_gap_left hB)
    ((Numeric.finite_interior (by decide : 0 < 5) t).trans (Nat.add_le_add_right h₅ _))

theorem cycle (hm : 55000011 ≤ m) :
    (2^(5000001*(E 2 m)))^11 ≤ E 3 (m+1) := by
  have hx := hm.trans (lower m 2)
  have h : 5000001*E 2 m * 11 ≤ E 2 (m+1) := calc
    _ ≤ 55000011 * E 2 m := by omega
    _ ≤ E 2 m * E 2 m := Nat.mul_le_mul_right _ hx
    _ = (2^(2^m))^2 := (Nat.pow_two _).symm
    _ = 2^(2^(m+1)) := by rw [← Nat.pow_mul, Nat.pow_succ 2 m]
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem double_mono {a b : ℕ} (h : a ≤ b) : 2^(2^a) ≤ E 2 b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem at_level (hm : 55000011 ≤ m) (h : Limits (parameters D U) (E 2 m))
    (hd : 6*contactBudget+6 ≤ D) (hu : totalBudget contactBudget D ≤ U)
    (hc : WidthCertificate) (t : ℕ) : (countedPairs t).ncard ≤ E 3 (m+1) := by
  let B := E 2 m
  let K := 2^(5000001*B)
  have h₁ : 2147483648 ≤ B := calc
    _ = 2^31 := by decide
    _ ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^(2^m) := Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le
  have h₂ := double_mono (Nat.le_trans (by decide : 5000000*5 ≤ 55000011) hm)
  have hv : 2^B ≤ K := Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 5000001))
  have hb : 2^(5000000*B)*B ≤ K := calc
    _ ≤ 2^(5000000*B)*2^B := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = K := by unfold K; rw [← Nat.pow_add, show 5000000*B+B = 5000001*B by ring]
  have hbk := Nat.lt_two_pow_self.le.trans hv
  exact (count_three h hd hu hc (h₁.trans hbk) hb (h₂.trans hbk) hv t).trans (cycle hm)

theorem three (hc : WidthCertificate) (t : ℕ) :
    (countedPairs t).ncard ≤ E 3 1000000000 :=
  at_level (m := 999999999) (by decide) limits le_rfl le_rfl hc t


end Singmaster.Numerals.Tower
