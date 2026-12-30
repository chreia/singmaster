module

public import Pascal.Prices.Repair
public import Pascal.Transport.Middle

/-!
# Uniform estimates for the middle path

With 2R middle blocks, all reduced steps use at most 2^(r+R)
as inverse aperture. Each step, including all its repairs, has a
common shift bound of four times the innermost exponent in bits.
-/

@[expose] public section

namespace Singmaster.Prices

open Hermite Transport

variable {L q U C K B l r R W ℓ : ℕ}

def repairLoss (C : ℕ) := 6*C+96
def middleLoss (C : ℕ) := 2*(pathLoss C+176*repairLoss C) + (2+repairLoss C)
def middleCost (L r q Y : ℕ) := 218688*L*2^r*q*Y

theorem middle_peak (r R : ℕ) (i : Fin (4*(2*R))) : u r (2*R) i ≤ 2^(r+R) :=
  Nat.pow_le_pow_right (by decide) (v_middle _ _ _)

theorem helper_bits (L q r R l : ℕ) :
    (∑ i : Fin (4*(2*R)), expansionBits (nodes L (u r (2*R) i)) (q/u r (2*R) i)
      (4*l)) ≤ 4*(2*R)*(960*L*2^(r+R)*q*l) := by
  have h (i : Fin (4*(2*R))) :
      expansionBits (nodes L (u r (2*R) i)) (q/u r (2*R) i) (4*l) ≤
        960*L*2^(r+R)*q*l := by
    have hh := (nodes_size L q (u r (2*R) i)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (middle_peak r R i)))
    rw [expansionBits, Nat.mul_assoc 120]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 120 hh)).trans_eq (by ring)
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])

theorem repair_bits (L q r R l : ℕ) :
    repairBits (nodes L (2^(r+R))) (q/2^(r+R)) (4*l) ≤ 576*L*2^(r+R)*q*l := by
  rw [repairBits, Nat.mul_assoc 72]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 72 (nodes_size L q _))).trans_eq
    (by ring)

theorem middle_height (z : Layout L q K (2*R) r B) (l : ℕ) :
    let U := 2^(r+R)
    let repair := repairBits (nodes L U) (q/U) (4*l)
    2*(z.route.bits (fun _ => 4*l) + 4*(2*R)*(22*repair)) + repair ≤
      middleCost L r q (l*4^R) := by
  dsimp only
  have hb : z.route.bits (fun _ => 4*l) ≤ 4*(2*R)*(960*L*2^(r+R)*q*l) :=
    helper_bits _ _ _ _ _
  have hr := repair_bits L q r R l
  apply (Nat.add_le_add (Nat.mul_le_mul_left 2
    (Nat.add_le_add hb (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)))) hr).trans
  rw [pow_add, middleCost, show (4:ℕ)^R = 2^R * 2^R by rw [← mul_pow]; rfl]
  have hp := Nat.mul_le_mul_right (L*2^r*2^R*q*l)
    (show R+1 ≤ 2^R from Nat.lt_two_pow_self)
  calc
    _ = (218112*R+576)*(L*2^r*2^R*q*l) := by ring
    _ ≤ 218688*(R+1)*(L*2^r*2^R*q*l) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 218688*(2^R*(L*2^r*2^R*q*l)) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hp
    _ = _ := by ring

theorem repair_rate_sum (C r R : ℕ) :
    ((4*(2*R):ℕ):ℚ) * (22 * repairRate C (2^(r+R))) ≤
      (176*(repairLoss C:ℚ))/2^r := by
  have hR : (R:ℚ) ≤ 2^R := by exact_mod_cast Nat.lt_two_pow_self.le
  change _ * (22 * ((repairLoss C:ℚ) / ((2^(r+R):ℕ):ℚ))) ≤ _
  push_cast
  rw [← mul_div_assoc, ← mul_div_assoc, pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right hR
    (show 0 ≤ (repairLoss C:ℚ)*2^r by positivity)]

theorem center_rate {m : ℕ} (hm : 2^r ≤ m) : centerRate m ≤ 2/2^r := by
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hm)

theorem repair_rate_le (C r R : ℕ) :
    repairRate C (2^(r+R)) ≤ (repairLoss C:ℚ)/2^r := by
  change ((repairLoss C:ℚ)/((2^(r+R):ℕ):ℚ)) ≤ _
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

namespace Layout

variable (z : Layout L q K (2*R) r B)

theorem aux_height (l : ℕ) :
    z.route.auxTurnBits (fun _ => 4*l) (2^(r+R)) (4*l) ≤ middleCost L r q (l*4^R) := by
  apply le_trans _ (middle_height z l)
  unfold Route.auxTurnBits
  exact le_of_eq (by ring)

theorem center :
    centerRate z.route.last ≤ 2/2^r := by
  rw [z.last_eq]
  have hk : K ≤ K*4^(2*R) := Nat.le_mul_of_pos_right _ (by positivity)
  have h := z.wide
  exact center_rate (Nat.pow_le_pow_right (by decide) (by omega))

theorem turn_rate (W : ℕ) :
    2*z.route.rate W + centerRate z.route.last ≤ (middleLoss (lossConst L W):ℚ)/2^r := by
  let C := lossConst L W
  apply (add_le_add (mul_le_mul_of_nonneg_left (z.rate W) (by norm_num)) z.center).trans
  change (2*((pathLoss C:ℚ)/2^r)+2/2^r) ≤ _
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 2*pathLoss C+2 ≤ middleLoss C by unfold middleLoss; omega)

theorem aux_rate (W : ℕ) :
    z.route.auxTurnRate W (2^(r+R)) ≤ (middleLoss (lossConst L W):ℚ)/2^r := by
  let C := lossConst L W
  have hb : ((44:ℚ)*↑(4*(2*R):ℕ)+1)*repairRate C (2^(r+R)) ≤
      2*(176*(repairLoss C:ℚ)/2^r) + (repairLoss C:ℚ)/2^r := by
    linarith only [repair_rate_sum C r R, repair_rate_le C r R]
  unfold Route.auxTurnRate
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (z.rate W)
    (by norm_num : (0:ℚ) ≤ 2)) z.center) hb).trans_eq
  change 2*((pathLoss C:ℚ)/2^r) + 2/2^r + _ = (middleLoss C:ℚ)/2^r
  unfold middleLoss
  push_cast
  ring

end Layout
end Singmaster.Prices
