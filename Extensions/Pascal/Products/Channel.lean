module

public import Pascal.Products.Scheduled

/-!
# Exact packet schedule

The extra factor four in the block divisibility condition makes
both decoder inequalities equalities with aperture one.
-/

@[expose] public section

namespace Singmaster.Products.Plan

variable (σ : Plan) {t : ℕ}

def packetIndex := σ.n + σ.j + 1
def packet (t : ℕ) := depth t σ.packetIndex
def channels := 4 * σ.blocks
def channelCost := 1 + 4*σ.P*σ.C

theorem packet_pos (t : ℕ) : 0 < σ.packet t := depth_positive t _
theorem packet_le (t : ℕ) : σ.packet t ≤ dataHeight t := depth_le_height t _
theorem channelCost_pos : 0 < σ.channelCost := Nat.add_pos_left Nat.one_pos _
theorem P_pos : 0 < σ.P := Nat.pow_pos (by decide : 0 < 4)

theorem channel_scale : 4^σ.packetIndex = σ.channels * σ.P := by
  unfold packetIndex channels blocks P
  rw [pow_succ', pow_add, Nat.mul_assoc]

namespace Ready

variable {σ} (h : σ.Ready t)

include h

theorem channel_total : σ.channels * σ.packet t * σ.P = dataHeight t := by
  rw [show σ.channels * σ.packet t * σ.P = σ.packet t * (σ.channels * σ.P) by ac_rfl,
    ← σ.channel_scale]
  exact depth_mul h.blocks_fit

theorem channel_le : σ.channels * σ.packet t ≤ dataHeight t :=
  (Nat.le_mul_of_pos_right _ σ.P_pos).trans_eq h.channel_total

theorem packet_div : σ.packet t = dataHeight t / 4^σ.packetIndex :=
  (depth_div h.blocks_fit).symm

theorem packet_eq : σ.packet t = dataHeight t / (4*σ.blocks*σ.P) := by
  rw [h.packet_div, σ.channel_scale]
  rfl

theorem jet_eq : σ.jet t = 4*σ.packet t := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h.schedule.blocks σ.P_pos)
  change σ.blocks * σ.P * (dataHeight t / σ.blocks / σ.P) = _
  rw [h.schedule.jet_total, ← h.channel_total]
  unfold channels
  ac_rfl

theorem power_eq : σ.power t = 4*σ.P*σ.packet t := by
  have ho : σ.P * σ.jet t = σ.power t := h.schedule.order_exact
  rw [← ho, h.jet_eq]
  ac_rfl

theorem packet_size (p : ℕ) :
    4*(σ.packet t*p) = σ.jet t*p ∧
    σ.packet t*p + σ.C*σ.power t*p = σ.channelCost*σ.packet t*p := by
  rw [h.jet_eq, h.power_eq]
  unfold channelCost
  constructor <;> ring

theorem packet_dvd {r k : ℕ} (hr : r + 2*σ.packetIndex ≤ heightIndex t)
    (hk : k ≤ heightIndex t) : 2^(r+k) ∣ σ.packet t := by
  have hi : σ.packetIndex ≤ heightIndex t := h.blocks_fit
  change 2^(r+k) ∣ (2^2)^(heightIndex t - σ.packetIndex)
  rw [← pow_mul]
  exact Nat.pow_dvd_pow 2 (by omega)

end Ready

end Singmaster.Products.Plan
