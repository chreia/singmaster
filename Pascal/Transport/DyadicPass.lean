module

public import Pascal.Transport.DyadicSupport
public import Pascal.Prices.Costs

/-!
# Explicit transport costs at the dyadic scales
-/

@[expose] public section

noncomputable section

namespace Singmaster.Prices

open Hermite Transport

def prefixRate (L j : ℕ) : ℚ :=
  (pathLoss (lossConst L 1):ℚ) / 2^aperture j

def individualRate (L j g : ℕ) : ℚ :=
  (passLoss (lossConst L 1):ℚ) / 2^aperture (j+g)

namespace Dyadic

variable {L j g v R d h p ℓ : ℕ} (s : Dyadic L j g v R d h) [Fact p.Prime]
  {y y' : ℤ}

local notation "F" => packetMap p L (channelOrder h d) (channelOrder h d)

theorem prefix_estimate (hp : 2*L*(channelOrder h d)^2 ≤ p) :
    Estimate F (Subtype.val ∘ s.pass.read s.common_dvd) s.pass.start
      (s.pass.common s.common.route) s.commonBits (prefixRate L j) :=
  (s.pass.estimate_prefix s.common.route s.common_dvd s.transition
    (s.common.scales (s.full_packet hp) (Nat.pow_pos (by decide : 0 < 2))) s.common.bits_ok).mono
      le_rfl (s.common.rate 1)

theorem target_estimate (hp : 2*L*(channelOrder h d)^2 ≤ p) (hy : y.natAbs ≤ s.pass.middle.last) :
    Estimate F s.pass.start (s.pass.finish y) (s.pass.target y)
      s.targetBits (individualRate L j g) :=
  (s.pass.estimate_target (s.outside.scales (s.full_packet hp) (Nat.pow_pos (by decide : 0 < 2))) s.outside.bits_ok
    (s.middle.scales (s.full_packet hp) (Nat.pow_pos (by decide : 0 < 2))) s.middle.bits_ok hy).mono
      le_rfl (s.target_rate 1)

theorem helper_estimate (hp : 2*L*(channelOrder h d)^2 ≤ p)
    (hℓ : 2*L*(channelOrder h d)^2 < ℓ) (hc : ℓ^2 ≤ 2^level h (v+2*R))
    (hy : y.natAbs ≤ s.pass.middle.last) (hy' : y'.natAbs ≤ s.pass.middle.first)
    (he : y' ≡ y [ZMOD (↑(ℓ^2 : ℕ) : ℤ)]) :
    Layer.Compatible ℓ (s.pass.target y) (s.pass.helper ℓ y y') ∧
    Estimate F s.pass.start (s.pass.finish y') (s.pass.helper ℓ y y')
      s.helperBits (individualRate L j g) := by
  have he' := s.pass.estimate_helper (c := fun _ => 4*level h (v+2*R))
    (s.outside.scales (s.full_packet hp) (Nat.pow_pos (by decide : 0 < 2))) s.outside.bits_ok
    (s.middle.scales (s.full_packet hp) (Nat.pow_pos (by decide : 0 < 2))) (s.repair_scale hp)
    (s.room_bound hℓ hc) (Nat.zero_lt_of_lt hℓ) (s.fit_bound hℓ hc)
    (s.shift_bits_bound hℓ hc) (s.repair_bits_bound hℓ hc) (by omega)
    (by rw [s.middle_first]; omega) hy hy' he
  exact ⟨he'.1,he'.2.mono le_rfl (s.helper_rate 1)⟩

theorem helper_den_le (hp : 2*L*(channelOrder h d)^2 ≤ p)
    (hℓ : 2*L*(channelOrder h d)^2 < ℓ) (hc : ℓ^2 ≤ 2^level h (v+2*R)) :
    s.pass.helperDen ≤ 2^s.helperBits :=
  (s.helper_estimate (y := 0) (y' := 0) hp hℓ hc (by simp) (by simp) .rfl).2.floor.height.1

end Dyadic
end Singmaster.Prices
