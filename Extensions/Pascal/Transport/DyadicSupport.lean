module

public import Pascal.Prices.Pass

/-!
# Buffer space for every admissible simulation prime
-/

@[expose] public section

noncomputable section

namespace Singmaster.Prices.Dyadic

open Hermite Transport

variable {L j g v R d h p ℓ : ℕ} (s : Dyadic L j g v R d h)
include s

theorem full_packet (hp : 2*L*(channelOrder h d)^2 ≤ p) :
    PacketData L (channelOrder h d) (channelOrder h d) 1 p :=
  ⟨s.order_pos, (one_mul _).symm.le, Nat.le_mul_of_pos_left _ s.positive, hp⟩

theorem enough_room (hℓ : 2*L*(channelOrder h d)^2 < ℓ)
    (hc : ℓ^2 ≤ 2^level h (v+2*R)) :
    RepairData ℓ L (channelOrder h d) (2^level h (v+2*R)) s.pass.outer.last := by
  have hn := hℓ.le.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hc)
  have hq : channelOrder h d ≤ 2*L*(channelOrder h d)^2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) s.positive))
  refine ⟨buffer_small (le_trans ?_ s.inner_ge), hc, hq.trans hn, hn, ?_⟩
  · rw [boxExp_eq]
    exact le_trans (by decide : 8 ≤ 4^3) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [s.outer_last, ← s.inner_mul]
    exact buffer_relation s.gap _

theorem main_coprime (hℓ : ℓ.Prime) (hn : 2*L*(channelOrder h d)^2 < ℓ) :
    ℓ.Coprime s.pass.targetDen :=
  s.pass.targetDen_coprime hℓ (fun i => (s.outside.nodes_small i).trans_lt hn)
    (fun i => (s.middle.nodes_small i).trans_lt hn)

theorem auxiliary_coprime (hℓ : ℓ.Prime) (hn : 2*L*(channelOrder h d)^2 < ℓ) :
    ℓ.Coprime s.pass.helperDen :=
  s.pass.helperDen_coprime hℓ (fun i => (s.outside.nodes_small i).trans_lt hn)
    (fun i => (s.middle.nodes_small i).trans_lt hn) ((node_bound L s.repair_le).trans_lt hn)

theorem repair_scale (hp : 2*L*(channelOrder h d)^2 ≤ p) :
    PacketScale L (channelOrder h d) (channelOrder h d) 1 p s.pass.v :=
  (s.full_packet hp).scale s.repair_dvd s.repair_pos

theorem room_bound (hℓ : 2*L*(channelOrder h d)^2 < ℓ) (hc : ℓ^2 ≤ 2^level h (v+2*R)) :
    Room s.pass.v (nodes L s.pass.v) s.pass.outer.last ℓ (4*2^level h (v+2*R)) :=
  (s.enough_room hℓ hc).spacious s.repair_pos s.repair_le

theorem fit_bound (hℓ : 2*L*(channelOrder h d)^2 < ℓ) (hc : ℓ^2 ≤ 2^level h (v+2*R))
    (i : Fin (4*(2*R))) :
    2*ℓ^2+nodes L (s.pass.middle.aperture i) ≤ 4*2^level h (v+2*R) :=
  (s.enough_room hℓ hc).fits (Nat.le_of_dvd s.order_pos (u_dvd s.middle.divides i))

theorem repair_bits_bound (hℓ : 2*L*(channelOrder h d)^2 < ℓ) (hc : ℓ^2 ≤ 2^level h (v+2*R)) :
    2+nodes L s.pass.v+Word.repairRadius ℓ (4*2^level h (v+2*R)) ≤ 2^(4*level h (v+2*R)) := by
  rw [Nat.mul_comm 4 (level h _), pow_mul]
  exact (s.enough_room hℓ hc).second_bits s.repair_le

theorem shift_bits_bound (hℓ : 2*L*(channelOrder h d)^2 < ℓ) (hc : ℓ^2 ≤ 2^level h (v+2*R))
    (i : Fin (4*(2*R))) :
    2+nodes L (s.pass.middle.aperture i)+ℓ^2 ≤ 2^(4*level h (v+2*R)) := by
  rw [Nat.mul_comm 4 (level h _), pow_mul]
  exact (s.enough_room hℓ hc).first_bits
    (Nat.le_of_dvd s.order_pos (u_dvd s.middle.divides i))

end Singmaster.Prices.Dyadic
