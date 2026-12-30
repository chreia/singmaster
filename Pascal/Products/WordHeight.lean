module

public import Pascal.Products.SamplePrimes

/-!
# Integer height estimates for the two ordinary word comparisons

Each of five factors costs at most one hundredth of H log t. The
resulting products may include the full cardinality of the ordinary
alphabets and all row-sum and denominator bounds.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {t H D C g X Y x y a v m E F G J : ℕ}

/-- Both inequalities include the cost of the ordinary alphabets. -/
structure WordBounds (t H D C g X Y : ℕ) : Prop where
  low : X^6 * t^H ≤ g^6
  high : Y ≤ t^((2*(D+C+2)+1)*H)
  gcd_le : g ≤ t^(D*H)

/-- The common allowance for each of the five types of loss. -/
def Charged (t H x : ℕ) : Prop := x^100 ≤ t^H

namespace Charged

theorem mono (h : Charged t H y) (hx : x ≤ y) : Charged t H x :=
  (Nat.pow_le_pow_left hx 100).trans h

theorem of_power {d : ℕ} (ht : 0 < t) (ha : 0 < a) (hx : x^a ≤ t^d)
    (hd : d*100 ≤ H*a) : Charged t H x := by
  apply (Nat.pow_le_pow_iff_left ha.ne').mp
  rw [pow_right_comm x, ← pow_mul t H]
  apply (Nat.pow_le_pow_left hx _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right ht hd

theorem of_binary (ht : 0 < t) (hb : 1 < bits t)
    (hx : x^400 ≤ 2^(dataHeight t * dataHeight t)) : Charged t (dataHeight t) x :=
  binary_cost ht hb hx

theorem target_interpolation (ht : 0 < t) (ha : 900 ≤ a) (hJ : J+1 ≤ H)
    (hE : E^a ≤ t^(3*(J+1))) : Charged t H (E^3) := by
  have he : (E^3)^a ≤ t^(3*(J+1)*3) := by
    rw [pow_right_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left hE 3
  apply of_power ht (by omega : 0 < a) he
  have h := Nat.mul_le_mul_right H ha
  linarith only [h, hJ]

theorem helper_word (ht : 0 < t) (hv : 0 < v) (hm : 100*m*(D+C+12) ≤ v)
    (hJ : J+1 ≤ H) (hE : E^v ≤ t^(3*(J+1))) (hF : F^v ≤ t^(D*H))
    (hG : G^v ≤ t^((D+C+2)*H)) : Charged t H ((E^3 * max F G)^m) := by
  have hmax : (max F G)^v ≤ t^((D+C+2)*H) := by
    rcases le_total F G with h|h
    · rwa [max_eq_right h]
    · rw [max_eq_left h]
      exact hF.trans (Nat.pow_le_pow_right ht (Nat.mul_le_mul_right _ (by omega)))
  have hprod : (E^3 * max F G)^v ≤ t^((D+C+12)*H) := by
    rw [Nat.mul_pow, pow_right_comm E]
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left hE 3) hmax).trans
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right ht
    linarith only [hJ, Nat.zero_le H]
  have hpow : ((E^3 * max F G)^m)^v ≤ t^((D+C+12)*H*m) := by
    rw [pow_right_comm, Nat.pow_mul t]
    exact Nat.pow_le_pow_left hprod _
  apply of_power ht hv hpow
  linarith only [Nat.mul_le_mul_left H hm]

theorem five {x₁ x₂ x₃ x₄ x₅ : ℕ}
    (h₁ : Charged t H x₁) (h₂ : Charged t H x₂) (h₃ : Charged t H x₃)
    (h₄ : Charged t H x₄) (h₅ : Charged t H x₅) :
    (x₁*x₂*x₃*x₄*x₅)^20 ≤ t^H := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  rw [← Nat.pow_mul, show 20*5=100 by decide]
  simp only [Nat.mul_pow]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃)
    h₄) h₅).trans_eq (by ring)

end Charged

theorem low_with_loss (ht : 0 < t)
    (hs : F^30 * t^(7*H) ≤ g^30) (hW : x^20 ≤ t^H) :
    (F*x)^6 * t^H ≤ g^6 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  have hu : x^60 ≤ (t^H)^3 := by
    rw [show 60 = 20*3 by decide, Nat.pow_mul x]
    exact Nat.pow_le_pow_left hW _
  calc
    ((F*x)^6 * t^H)^10 = F^60 * x^60 * (t^H)^10 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow]
    _ ≤ F^60 * (t^H)^3 * (t^H)^10 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ = F^60 * t^(13*H) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm H]
    _ ≤ F^60 * t^(14*H) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right ht (Nat.mul_le_mul_right _ (by decide)))
    _ = (F^30 * t^(7*H))^2 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, show 7*H*2 = 14*H by ring]
    _ ≤ (g^30)^2 := Nat.pow_le_pow_left hs 2
    _ = (g^6)^10 := by rw [← Nat.pow_mul, ← Nat.pow_mul]

theorem WordBounds.of_loss (ht : 0 < t)
    (hs : F^30 * t^(7*H) ≤ g^30) (hg : g ≤ t^(D*H))
    (hG : G ≤ t^(2*(D+C+2)*H)) (hW : x^20 ≤ t^H)
    (hX : X ≤ F*x) (hY : Y ≤ max F G*x) : WordBounds t H D C g X Y := by
  have hF : F ≤ g := (Nat.pow_le_pow_iff_left (by decide : 30 ≠ 0)).mp
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos ht)).trans hs)
  have hmax : max F G ≤ t^(2*(D+C+2)*H) := max_le
    ((hF.trans hg).trans (Nat.pow_le_pow_right ht (Nat.mul_le_mul_right _ (by omega)))) hG
  refine ⟨(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)).trans
    (low_with_loss ht hs hW), ?_, hg⟩
  apply hY.trans
  rw [Nat.add_mul, Nat.one_mul, Nat.pow_add]
  exact Nat.mul_le_mul hmax ((Nat.le_self_pow (by decide : 20 ≠ 0) _).trans hW)

end Singmaster.Products
