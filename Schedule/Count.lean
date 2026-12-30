module

public import Schedule.Tune
public import Schedule.TowerInterior

/-!
# The interior cutoff and the sparse estimate

Writing `B = 2^u` and `K = B^(α+2)`, the bit exponent of the analytic
threshold times B is bounded by K. The cell estimate therefore covers
the intermediate range up to the analytic threshold.
-/

@[expose] public section
namespace Singmaster.Numerals.Direct
open Products Effective Prices Final Decoder Pair Contact.Elimination Numeric

private theorem count_sum {K B I : ℕ} (hk : 2147483648 ≤ K) (hb : B+1 ≤ K) :
    2*(B+(K+I+K^10+2)+(B+1)^2) ≤ K^11+2*I := by
  have h₁ : K ≤ K^10 := Nat.le_self_pow (by decide) _
  have h₂ : (B+1)^2 ≤ K^10 := (Nat.pow_le_pow_left hb 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have h₃ := Nat.mul_le_mul_left (K^10) (show 15 ≤ K by omega)
  rw [Nat.pow_succ K 10]
  omega

theorem compatible {s : Plan} (h : Fixed s) :
    Compatible s 1917 6866 := by
  refine ⟨h.D,?_,?_⟩
  · rw [h.D,h.C]
  rw [h.e]; decide

theorem combined {s : Plan} {W Z : ℝ}
    (hc : Compatible s 1917 (totalBudget contactBudget 1917))
    (hd : 3*contactBudget ≤ 1917+135)
    (z : Tuned s 69 15 tau W Z)
    (bad : Contradiction s.D 15 tau W Z)
    {α : ℕ} (u : ℕ) (hu : 20*α ≤ u) (hu₀ : 31 ≤ u)
    (gap : ∀ {c t : ℕ}, 0 < c → Nearby.PairGap t c (2^((1000000*c)^α)))
    (hb : nativeFloor s 69 15 ≤ 2^u) (t : ℕ) {I : ℕ}
    (hsq : ((leftPairs t).filter fun p => p.1 ≤ p.2^2).card ≤ I) :
    (countedPairs t).ncard ≤ 2^(u*((α+2)*11)) + 2*I := by
  let B := 2^u
  let K := B^(α+2)
  have hl : 2147483648 ≤ B := calc
    _ = 2^31 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hu₀
  have hs : B ≤ K := Nat.le_self_pow (by omega) _
  have hs' : B+1 ≤ K := by
    have h₂ : B^1 < B^(α+2) := Nat.pow_lt_pow_right (by omega) (by omega)
    rwa [Nat.pow_one] at h₂
  have he : (1000000*B)^α * B ≤ K := by
    have ha : 1000000^α ≤ B :=
      ((Nat.pow_le_pow_left (by decide : 1000000 ≤ 2^20) α).trans_eq
        (Nat.pow_mul 2 20 α).symm).trans (Nat.pow_le_pow_right (by decide) hu)
    rw [Nat.mul_pow]
    apply (Nat.mul_le_mul_right B (Nat.mul_le_mul_right (B^α) ha)).trans_eq
    rw [← Nat.pow_succ', ← Nat.pow_succ]
  have hi := Overlap.interior_of_gap (hl.trans hs) he t
    (gap (by omega : 0 < B)) hsq
  apply ((count_native hc hd z bad hb hi).trans (count_sum (hl.trans hs) hs')).trans_eq
  unfold K B
  rw [← Nat.pow_mul, ← Nat.pow_mul]

end Singmaster.Numerals.Direct
