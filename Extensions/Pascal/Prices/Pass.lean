module

public import Pascal.Prices.Levels
public import Pascal.Transport.Endpoints

/-!
# A pass with fixed endpoint multiplicities

The common prefix, target transport and every helper act on one
alphabet. Its size is at most 2^(18 H).
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Hermite Transport

variable {L j g v R d h r l B q b : ℕ}

def passLoss (C : ℕ) := 2*(pathLoss C+8)+middleLoss C

theorem alphabet_dvd (L q : ℕ) (hb : b ≤ B) : (2^b)^4 ∣ alphabet L q B :=
  dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (Nat.pow_dvd_pow 2 hb) 4).trans
    (pow_dvd_pow _ (by decide : 4 ≤ 8))) _

theorem attach_bound (hr : r ≤ l) (hR : 1 ≤ R) :
    attachRate (2^l) (2^(l*4^R)) ≤ 8/2^r := by
  have h : (2:ℕ)^l*2^r ≤ 2^(l*4^R) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (by have := Nat.mul_le_mul_left l (Nat.le_self_pow (by omega : R ≠ 0) 4); omega)
  unfold attachRate
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast (show 8*(2^l)*2^r ≤ 8*2^(l*4^R) from
    (Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ h))

namespace Dyadic

variable (s : Dyadic L j g v R d h)

include s

theorem entry_ge : aperture (j+g) ≤ level h (v+2*R) := by
  apply le_trans _ s.inner_ge
  unfold boxExp base
  omega

theorem small : s.middle.route.first ≤ s.outside.route.last := by
  rw [s.middle.first, s.outside.last_eq, s.inner_eq, s.outside_last]
  exact Nat.pow_le_pow_right (by decide) (level_mono h (by omega))

def pass : Pass (alphabet L (channelOrder h d) (level h v)) L (channelOrder h d)
    (4*(outsideBlocks j g v R h)) (4*(2*R)) where
  outer := s.outside.route
  middle := s.middle.route
  v := repairAperture j g R
  buffer_dvd := by
    rw [s.outside.last_eq, s.outside_last]
    exact alphabet_dvd _ _ (level_mono _ (by omega))
  top_dvd := by
    rw [s.middle.last_eq, s.inner_last]
    exact alphabet_dvd _ _ le_rfl
  small := s.small

theorem common_first : s.common.route.first = 2^boxExp j := s.common.first

theorem outer_first : s.pass.outer.first = 2^boxExp (j+g) := s.outside.first

theorem transition : s.common.route.last = s.pass.outer.first := by
  rw [s.outer_first, s.common.last_eq, box_add]

theorem outer_last : s.pass.outer.last = 2^level h (v+R) :=
  s.outside.last_eq.trans (congrArg (fun x => 2^x) s.outside_last)

theorem middle_first : s.pass.middle.first = 2^level h (v+2*R) :=
  s.middle.first.trans (congrArg (fun x => 2^x) s.inner_eq)

theorem middle_last : s.pass.middle.last = 2^level h v :=
  s.middle.last_eq.trans (congrArg (fun x => 2^x) s.inner_last)

theorem common_dvd :
    s.common.route.first^4 ∣ alphabet L (channelOrder h d) (level h v) := by
  rw [s.common_first]
  apply alphabet_dvd
  apply le_trans _ (s.inner_ge.trans (level_mono h (by omega : v ≤ v+2*R)))
  rw [boxExp_eq, boxExp_eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem outer_dvd :
    s.pass.outer.first^4 ∣ alphabet L (channelOrder h d) (level h v) := by
  rw [s.outer_first]
  exact alphabet_dvd _ _ (s.inner_ge.trans (level_mono h (by omega)))

theorem enter_rate (W : ℕ) :
    s.pass.enterRate W ≤ ((pathLoss (lossConst L W):ℚ) + 8) / 2^aperture (j+g) := by
  rw [Pass.enterRate, add_div, s.middle_first, s.outer_last, ← s.inner_mul]
  exact add_le_add (s.outside.rate W) (attach_bound s.entry_ge s.gap)

theorem target_rate (W : ℕ) :
    s.pass.targetRate W ≤ (passLoss (lossConst L W):ℚ) / 2^aperture (j+g) := by
  apply (add_le_add (mul_le_mul_of_nonneg_left (s.enter_rate W)
    (by norm_num : (0:ℚ) ≤ 2)) (s.middle.turn_rate W)).trans_eq
  unfold passLoss
  push_cast
  ring

theorem helper_rate (W : ℕ) :
    s.pass.helperRate W ≤ (passLoss (lossConst L W):ℚ) / 2^aperture (j+g) := by
  apply (add_le_add (mul_le_mul_of_nonneg_left (s.enter_rate W)
    (by norm_num : (0:ℚ) ≤ 2)) (s.middle.aux_rate W)).trans_eq
  unfold passLoss
  push_cast
  ring

theorem repair_pos : 0 < s.pass.v := by
  change 0 < repairAperture j g R
  unfold repairAperture
  positivity

theorem index_pos : 0 < Fintype.card s.pass.Index := by
  rw [s.pass.index_card]
  have he : s.pass.v ≤ channelOrder h d := s.repair_le
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (nodes_pos s.positive s.repair_pos)
    (Nat.div_pos he s.repair_pos))
    (Nat.pow_pos <| s.outer_last.symm ▸ (Nat.pow_pos (by decide : 0 < 2))))
    (alphabet_pos s.positive s.order_pos _)

theorem index_le : Fintype.card s.pass.Index ≤ 2^(18*4^h) := by
  rw [s.pass.index_card, s.outer_last]
  let H := 4^h
  have hL : 2*L ≤ 2^H := (s.degree.trans ((aperture_mono j g).trans
    (s.entry_ge.trans (level_le _ _)))).trans Nat.lt_two_pow_self.le
  have hq := channel_order_le h d
  have hq' : channelOrder h d ≤ 2^H := hq.trans Nat.lt_two_pow_self.le
  have hv : s.pass.v ≤ 2^H := s.repair_le.trans hq'
  have hj := (nodes_size L (channelOrder h d) s.pass.v).trans
    (Nat.mul_le_mul (Nat.mul_le_mul hL hv) hq')
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (level_le h (v+R))
  have hD := alphabet_bound hL hq (level_le h v)
  apply (Nat.mul_le_mul (Nat.mul_le_mul hj (Nat.pow_le_pow_left hw 4)) hD).trans_eq
  change 2^H*2^H*2^H*(2^H)^4*2^(11*H) = 2^(18*H)
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring

end Dyadic
end Singmaster.Prices
