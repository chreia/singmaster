module

public import Pascal.Prices.Path
public import Pascal.Hermite.Scale
public import Pascal.Transport.Rates

/-!
# Simultaneous alphabet, height and error bounds for a path
-/

@[expose] public section

namespace Singmaster.Prices

open Hermite Transport

variable {A L r k q C K B M : ℕ}

def alphabet (L q B : ℕ) := (2*L)*q^2*(2^B)^8

theorem alphabet_pos (hL : 0 < L) (hq : 0 < q) (B : ℕ) :
    0 < alphabet L q B := by unfold alphabet; positivity

theorem order_dvd {U m : ℕ} (L : ℕ) (hU : U ∣ q) (hm : m ∣ 2^B) (hM : M ∣ 2^B) :
    order (nodes L U) (q/U) m M ∣ alphabet L q B := by
  rw [order, nodes, Nat.mul_assoc (2*L*U), Nat.mul_div_cancel' hU]
  rw [alphabet, show 8 = 4+4 by decide, pow_add, sq, ← mul_assoc, ← mul_assoc]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) hU)
    (dvd_refl _)) (pow_dvd_pow_of_dvd hm _)) (pow_dvd_pow_of_dvd hM _)

theorem path_order (L : ℕ) (hq : 2^(r+k) ∣ q) (hend : 4*(K*4^k) ≤ B)
    (i : Fin (4*k)) :
    order (nodes L (u r k i)) (q/u r k i)
      (radius K k i.castSucc) (radius K k i.succ) ∣ alphabet L q B :=
  order_dvd L (u_dvd hq i)
    ((radius_dvd _ _ _).trans (Nat.pow_dvd_pow _ hend))
    ((radius_dvd _ _ _).trans (Nat.pow_dvd_pow _ hend))

theorem aperture_size (hL : 2*L ≤ 2^A) (hK : A+3*r ≤ K) (hr : 0 < r)
    (i : Fin (4*k)) : u r k i * nodes L (u r k i) ≤ 2^(K*4^(i.val/4)) := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (v_allowed hr hK i))
  rw [nodes, pow_add, Nat.mul_comm 3, pow_mul]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hL)))
  unfold u
  exact le_of_eq (by ring)

theorem spacing (hL : 2*L ≤ 2^A) (hK : A+3*r ≤ K) (hr : 0 < r)
    (i : Fin (4*k)) :
    Spacing (u r k i) (nodes L (u r k i)) (radius K k i.castSucc) (radius K k i.succ) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := exponent_step K i.val
  have hv := v_allowed hr hK i
  have hu := aperture_size hL hK hr i
  change Spacing _ _ (2^exponent K i.val) (2^exponent K (i.val+1))
  refine ⟨u_pos _ _ _, Nat.pow_le_pow_right (by decide) (by omega),
    hu.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_, ?_⟩
  · apply (Nat.mul_le_mul_right _ hu).trans
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [u, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem step_bound (hL : 2*L ≤ 2^A) (hK : A+3*r ≤ K) (hr : 0 < r)
    (i : Fin (4*k)) :
    2 + nodes L (u r k i) + radius K k i.succ ≤ 2^stepBits K k i := by
  let S := K*4^(i.val/4)
  have hp : 0 < S := Nat.mul_pos (by omega) (by positivity)
  have hs := spacing hL hK hr i
  have hnode := (Nat.le_mul_of_pos_left _ hs.pos).trans (hs.first.trans hs.growing)
  have hm : radius K k i.succ ≤ 2^(16*S) :=
    Nat.pow_le_pow_right (by decide) (exponent_step K i.val).2.2.2
  have ht : 2 ≤ 2^(16*S) := Nat.le_self_pow (by omega) _
  change _ ≤ 2^(20*S)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 16*S+2 ≤ 20*S by omega))
  rw [pow_add]
  omega

def pathLoss (C : ℕ) := 16*(10*C+528)
def pathCost (L r q T : ℕ) := 4800*L*2^r*q*T

theorem path_rate (C r k : ℕ) :
    (∑ i : Fin (4*k), expandRate C (u r k i)) ≤ (pathLoss C:ℚ)/2^r := by
  let a := ((10*C+528:ℕ):ℚ)
  calc
    _ = a * ∑ i : Fin (4*k), (1:ℚ)/u r k i := by
      simp only [Finset.mul_sum, expandRate, mul_one_div, a]
    _ ≤ a * (16/2^r) := mul_le_mul_of_nonneg_left (inverse_sum r k) (by unfold a; positivity)
    _ = _ := by
      unfold a pathLoss
      push_cast
      ring

theorem path_height (L q r K k : ℕ) :
    (∑ i : Fin (4*k), expansionBits (nodes L (u r k i)) (q/u r k i) (stepBits K k i)) ≤
      pathCost L r q (4*(K*4^k)) := by
  calc
    _ ≤ 4800*L*q*K * ∑ i : Fin (4*k), u r k i * 4^(i.val/4) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [expansionBits, Nat.mul_assoc 120]
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 120
        (nodes_size L q (u r k i)))).trans_eq
      unfold stepBits
      ring
    _ ≤ 4800*L*q*K * (4*2^r*4^k) := Nat.mul_le_mul_left _ (forward_sum _ _)
    _ = _ := by unfold pathCost; ring

theorem alphabet_bound {H : ℕ} (hL : 2*L ≤ 2^H) (hq : q ≤ H) (hB : B ≤ H) :
    alphabet L q B ≤ 2^(11*H) := by
  have hq' : q ≤ 2^H := hq.trans Nat.lt_two_pow_self.le
  have hB' := Nat.pow_le_pow_right (by decide : 0 < 2) hB
  apply (Nat.mul_le_mul (Nat.mul_le_mul hL (Nat.pow_le_pow_left hq' 2))
    (Nat.pow_le_pow_left hB' 8)).trans_eq
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

end Singmaster.Prices
