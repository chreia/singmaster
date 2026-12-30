module

public import Pascal.Transport.BankSchedule
public import Pascal.Packet.EndpointHeight
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Packet banks for a scheduled pair of binomial coefficients
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Packet

variable {σ : Plan} {t j g p : ℕ} {n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'}
  (z : σ.BankReady t j g) (s : σ.Prepared h h')

abbrev Label (σ : Plan) (m m' : ℕ) := Fin (σ.labels m) × Fin (σ.labels m')
abbrev Channels (σ : Plan) := Fin σ.blocks × Fin 4
abbrev Wire := z.grid.pass.Wires (Fin σ.blocks)
abbrev InputMask := Symbol z.grid.common.route.first
abbrev OutputMask := Symbol z.grid.pass.outer.first



def mainNum (h : Left t n m) (h' : Left t n' m') :=
  z.grid.pass.targetNum z.grid.common.route (Fin σ.blocks) (σ.target h h').point

def auxNum (ℓ : Sample t) := z.grid.pass.helperNum z.grid.common.route (Fin σ.blocks) ℓ.val (σ.target h h').point (s.auxiliary ℓ).point

abbrev denominator := z.grid.pass.transferDen z.grid.common.route

theorem channel_count (σ : Plan) : Fintype.card (Channels σ) = σ.channels := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  rfl

theorem wire_card : Fintype.card z.Wire = Fintype.card z.grid.pass.Index ^ σ.channels := by
  rw [Fintype.card_fun, channel_count]

theorem wire_bound : Fintype.card z.Wire ≤ 2^((18*σ.channels)*dataHeight t) := by
  rw [z.wire_card]
  refine (Nat.pow_le_pow_left z.grid.index_le _).trans_eq ?_
  rw [← pow_mul]
  unfold dataHeight
  congr 1
  ring

theorem wire_pos : 0 < Fintype.card z.Wire := by
  rw [z.wire_card]
  exact Nat.pow_pos z.grid.index_pos

theorem denominator_pos : 0 < z.denominator := z.grid.pass.transferDen_pos z.grid.common.route

variable [Fact p.Prime]

def mainBank (p : ℕ) [Fact p.Prime] (h : Left t n m) (h' : Left t n' m') :=
  z.grid.pass.targetBank z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd p (channelOrder (heightIndex t) σ.packetIndex) (σ.target h h').point

def auxBank (p : ℕ) [Fact p.Prime] (ℓ : Sample t) :=
  z.grid.pass.helperBank z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd p (channelOrder (heightIndex t) σ.packetIndex) ℓ.val (σ.target h h').point (s.auxiliary ℓ).point

def rankBudget (p : ℕ) [Fact p.Prime] (u : ℚ) :=
  allowance p (σ.channelCost*(channelOrder (heightIndex t) σ.packetIndex)*p) ((channelOrder (heightIndex t) σ.packetIndex)*p) (Fintype.card z.grid.pass.Index) u

abbrev sharedRank (p : ℕ) [Fact p.Prime] := z.rankBudget p (prefixRate σ.channelCost j)
abbrev separateRank (p : ℕ) [Fact p.Prime] := z.rankBudget p (individualRate σ.channelCost j g)

theorem at_helper (hp : bits t^3 ≤ p) (ℓ : Sample t) :
    z.grid.pass.AtHelper p (channelOrder (heightIndex t) σ.packetIndex) ℓ.val z.grid.helperBits (individualRate σ.channelCost j g) :=
  fun _ _ hy hy' he => z.grid.helper_estimate (z.nodes_le.trans hp)
    (z.sim_large ℓ) (z.sim_bound ℓ) hy hy' he

include s

theorem padded_denominator (hp : bits t^3 ≤ p) :
    z.grid.pass.helperDen ≤ 2^z.grid.helperBits := by
  obtain ⟨ℓ⟩ := s.sample_nonempty
  exact z.grid.pass.denominator_bound (z.at_helper hp ℓ)

theorem main_repair (hp : bits t^3 ≤ p) :
    Nonempty ((z.mainBank p h h').Repair (z.sharedRank p) (z.separateRank p)) :=
  let hn := z.nodes_le.trans hp
  z.grid.pass.target_repair z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    (z.grid.prefix_estimate hn) (fun _ => z.grid.target_estimate hn)
    (z.padded_denominator s hp) (z.target_cap s)

theorem aux_repair (hp : bits t^3 ≤ p) (ℓ : Sample t) :
    Nonempty ((z.auxBank s p ℓ).Repair (z.sharedRank p) (z.separateRank p)) :=
  z.grid.pass.helper_repair z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    (z.grid.prefix_estimate (z.nodes_le.trans hp)) (z.at_helper hp ℓ)
    (z.target_cap s) (z.helper_cap s ℓ) (s.helper ℓ).congruent

end Singmaster.Products.Plan.BankReady
