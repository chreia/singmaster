module

public import Pascal.Prices.Route
public import Pascal.Products.LogPower

/-!
# The helper scale and the buffer for all repairs
-/

@[expose] public section

namespace Singmaster.Prices

open Hermite Transport

variable {H b ℓ L q l f r R X Y U J : ℕ}

/-- The exponent l is the innermost fixed fraction H/f. -/
theorem polynomial_cap (hH : b ≤ H) (hf : H = f*l) (hf' : f ≤ l)
    (hl : Products.expThreshold 24 ≤ l) : b^12 ≤ 2^l := by
  have hb : b ≤ (l+1)^2 := hH.trans (hf.le.trans <|
    by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
  apply (Nat.pow_le_pow_left hb 12).trans
  rw [← pow_mul]
  exact Products.pow_succ_le_two_pow hl

theorem buffer_relation (hR : 1 ≤ R) (l : ℕ) : (2^l)^4 ≤ 2^(l*4^R) := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _))

theorem buffer_small (hl : 8 ≤ l) : 256 ≤ 2^l :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hl

structure RepairData (ℓ L q X Y : ℕ) : Prop where
  large : 256 ≤ X
  prime : ℓ^2 ≤ X
  order : q ≤ X
  nodeCap : 2*L*q^2 ≤ X
  room : X^4 ≤ Y

namespace RepairData

variable (h : RepairData ℓ L q X Y)

include h

theorem radius_le : Word.repairRadius ℓ (4*X) ≤ X^3 := by
  have hℓ : ℓ ≤ X := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h.prime
  have hx := h.large
  have hx' : X ≤ X^2 := Nat.le_self_pow (by decide) _
  unfold Word.repairRadius
  linarith only [hℓ,hx', Nat.mul_le_mul_right (X^2) hx]

theorem prefix_le : 4*X + 6 * Word.repairRadius ℓ (4*X) ≤ X^4 := by
  have hx' : X ≤ X^3 := Nat.le_self_pow (by decide) _
  linarith only [h.radius_le, hx', Nat.mul_le_mul_right (X^3) h.large]

theorem fits (hU : U ≤ q) : 2*ℓ^2+nodes L U ≤ 4*X := by
  have hn := (node_bound L hU).trans h.nodeCap
  have hp := h.prime
  omega

theorem first_bits (hU : U ≤ q) : 2+nodes L U+ℓ^2 ≤ X^4 := by
  have hn := (node_bound L hU).trans h.nodeCap
  have hx : X ≤ X^3 := Nat.le_self_pow (by decide) _
  linarith only [hn, h.prime, hx, h.large, Nat.mul_le_mul_right (X^3) h.large]

theorem second_bits (hU : U ≤ q) : 2+nodes L U+Word.repairRadius ℓ (4*X) ≤ X^4 := by
  have hn := (node_bound L hU).trans h.nodeCap
  have hx : X ≤ X^3 := Nat.le_self_pow (by decide) _
  linarith only [hn, h.radius_le, hx, h.large, Nat.mul_le_mul_right (X^3) h.large]

theorem spacious (h₀ : 0 < U) (hU : U ≤ q) :
    Room U (nodes L U) Y ℓ (4*X) := by
  have he : U*nodes L U ≤ Y := by
    apply (Nat.mul_le_mul (hU.trans h.order) ((node_bound L hU).trans h.nodeCap)).trans
    rw [← sq]
    exact (Nat.pow_le_pow_right (by have := h.large; omega) (by decide : 2 ≤ 4)).trans h.room
  exact ⟨h₀,he,(Nat.mul_le_mul he (h.prefix_le.trans h.room)).trans_eq (sq _).symm⟩

end RepairData

theorem repair_data (hℓ : ℓ^2 ≤ b^12) (hb : 2 ≤ b) (hL : 32*L ≤ b) (hq : q ≤ 4*b)
    (hR : 1 ≤ R) (hl : 8 ≤ l) (hcap : b^12 ≤ 2^l) :
    RepairData ℓ L q (2^l) (2^(l*4^R)) := by
  have hq' : q ≤ b^3 := hq.trans <|
    (Nat.mul_le_mul_right b (show 4 ≤ b^2 by exact Nat.pow_le_pow_left hb 2)).trans_eq
      (by ring)
  have h := (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 3 ≤ 12)).trans hcap
  exact ⟨buffer_small hl, hℓ.trans hcap, hq'.trans h,
    (node_cap hL hq).trans h, buffer_relation hR l⟩

end Singmaster.Prices
