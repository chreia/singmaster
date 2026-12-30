module

public import Pascal.Prices.Pass

/-!
# Binary heights for the padded target and every helper

The common prefix fits in the smaller allowance of the helper pass.
The target includes the cost of its common denominator with the helpers.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Hermite Transport

def transportCost (L j g : ℕ) := 260000*L*2^aperture (j+g)

namespace Dyadic

variable {L j g v R d h : ℕ} (s : Dyadic L j g v R d h)

abbrev commonBits := s.common.route.bits (stepBits (base j) g)

abbrev targetBits := s.pass.targetBits
  (stepBits (base (j+g)) (outsideBlocks j g v R h))
  (stepBits (innerBase h v R) (2*R))

abbrev helperBits := s.pass.helperBits
  (stepBits (base (j+g)) (outsideBlocks j g v R h))
  (fun _ => 4*level h (v+2*R)) (4*level h (v+2*R))

theorem common_le :
    s.commonBits ≤ 4800*L*2^aperture (j+g)*channelOrder h d*level h (v+R) := by
  apply s.common.height.trans
  rw [pathCost, box_add]
  have hh := s.inner_ge.trans (level_mono h (by omega : v+R ≤ v+2*R))
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (aperture_mono j g)
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)) hh

theorem outside_le :
    s.pass.outer.bits (stepBits (base (j+g)) (outsideBlocks j g v R h)) ≤
      4800*L*2^aperture (j+g)*channelOrder h d*level h (v+R) := by
  apply s.outside.height.trans_eq
  rw [pathCost, s.outside_last]

theorem target_le :
    s.targetBits ≤ 19200*L*2^aperture (j+g)*channelOrder h d*level h v := by
  have ho := s.outside_le.trans (Nat.mul_le_mul_left _
    (level_mono h (by omega : v ≤ v+R)))
  have hm := s.middle.height
  rw [pathCost, s.inner_last] at hm
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 ho)
    (Nat.mul_le_mul_left 2 hm)).trans_eq (by ring)

theorem helper_le :
    s.helperBits ≤ 228288*L*2^aperture (j+g)*channelOrder h d*level h (v+R) := by
  have hh := s.middle.aux_height (level h (v+2*R))
  rw [middleCost, s.inner_mul] at hh
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 s.outside_le) hh).trans_eq (by ring)

theorem helper_total :
    s.commonBits+s.helperBits ≤ transportCost L j g*channelOrder h d*level h (v+R) := by
  apply (Nat.add_le_add s.common_le s.helper_le).trans
  unfold transportCost
  linarith only [Nat.zero_le (L*2^aperture (j+g)*channelOrder h d*level h (v+R))]

theorem target_total :
    s.commonBits+(s.targetBits+s.helperBits) ≤ transportCost L j g*channelOrder h d*level h v := by
  have hmono := level_mono h (by omega : v ≤ v+R)
  have hs := s.common_le.trans (Nat.mul_le_mul_left _ hmono)
  have hh := s.helper_le.trans (Nat.mul_le_mul_left _ hmono)
  apply (Nat.add_le_add hs (Nat.add_le_add s.target_le hh)).trans
  unfold transportCost
  linarith only [Nat.zero_le (L*2^aperture (j+g)*channelOrder h d*level h v)]

end Dyadic
end Singmaster.Prices
