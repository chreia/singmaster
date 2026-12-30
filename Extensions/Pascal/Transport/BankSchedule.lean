module

public import Pascal.Transport.DyadicPass
public import Pascal.Products.ScheduledHelpers

/-!
# The dyadic transport schedule at a binomial value

The bound on the bit length depends only on the fixed parameters.
All simulation primes and all centers use the same pass.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan

open Prices Transport

variable (σ : Plan) {t j g p : ℕ} {n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'}

def bankThreshold (j g : ℕ) :=
  max (32*σ.channelCost) (4^max (j+g+3+σ.v+2*σ.R) (aperture (j+g) + 2*σ.packetIndex))

structure BankReady (t j g : ℕ) : Prop where
  ready : σ.Ready t
  grid : Dyadic σ.channelCost j g σ.v σ.R σ.packetIndex (heightIndex t)
  large : 32*σ.channelCost ≤ bits t

variable {σ}

theorem Ready.bank (s : σ.Ready t) (hd : 2*σ.channelCost ≤ aperture j)
    (hr : 1 ≤ σ.R) (hb : σ.bankThreshold j g ≤ bits t) : σ.BankReady t j g := by
  obtain ⟨hL,hb⟩ := max_le_iff.mp hb
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (heightIndex_ge hb)
  exact ⟨s,⟨σ.channelCost_pos,hd,hr,h₁,h₂⟩,hL⟩

theorem prepare_bank (σ : Plan) (h : Left t n m) (h' : Left t n' m')
    (hd : 2*σ.channelCost ≤ aperture j) (hr : 1 ≤ σ.R) (hmm : m ≤ m')
    (hm : σ.threshold (σ.bankThreshold j g) ≤ m)
    (hf : m^(σ.threshold (σ.bankThreshold j g)) ≤ n)
    (hf' : m'^(σ.threshold (σ.bankThreshold j g)) ≤ n') :
    σ.Prepared h h' ∧ σ.BankReady t j g := by
  obtain ⟨hb,hs⟩ := σ.prepare h h' hmm hm hf hf'
  exact ⟨hs, hs.ready.bank hd hr hb⟩

namespace BankReady

variable (z : σ.BankReady t j g)

include z

theorem order_eq : channelOrder (heightIndex t) σ.packetIndex = σ.packet t :=
  z.ready.packet_div.symm

theorem order_le : channelOrder (heightIndex t) σ.packetIndex ≤ 4 * bits t :=
  (channel_order_le _ _).trans (height_le_bits z.ready.bits_gt_one)

theorem nodes_le : 2*σ.channelCost*(channelOrder (heightIndex t) σ.packetIndex)^2 ≤ bits t ^ 3 :=
  node_cap z.large z.order_le

theorem sim_prime (ℓ : Sample t) : ℓ.val.Prime :=
  (mem_samplePrimes z.ready.bits_large ℓ.property).1

theorem sim_large (ℓ : Sample t) :
    2*σ.channelCost*(channelOrder (heightIndex t) σ.packetIndex)^2 < ℓ.val :=
  z.nodes_le.trans_lt (mem_samplePrimes z.ready.bits_large ℓ.property).2.1

theorem sim_bound (ℓ : Sample t) :
    ℓ.val^2 ≤ 2^level (heightIndex t) (σ.v+2*σ.R) := z.ready.sample_le ℓ.property

theorem target_coprime (ℓ : Sample t) : ℓ.val.Coprime z.grid.pass.targetDen :=
  z.grid.main_coprime (z.sim_prime ℓ) (z.sim_large ℓ)

theorem helper_coprime (ℓ : Sample t) : ℓ.val.Coprime z.grid.pass.helperDen :=
  z.grid.auxiliary_coprime (z.sim_prime ℓ) (z.sim_large ℓ)

theorem target_cap (s : σ.Prepared h h') (i : Fin (σ.labels m) × Fin (σ.labels m')) (k : Fin 4) :
    ((σ.target h h').point i k).natAbs ≤ z.grid.pass.middle.last := by
  rw [z.grid.middle_last]
  exact (Nat.le_succ _).trans (s.target_cap i k).le

theorem helper_cap (s : σ.Prepared h h') (ℓ : Sample t)
    (i : Fin (σ.labels m) × Fin (σ.labels m')) (k : Fin 4) :
    ((s.auxiliary ℓ).point i k).natAbs ≤ z.grid.pass.middle.first := by
  rw [z.grid.middle_first]
  exact (Nat.le_succ _).trans (s.helper_cap ℓ i k).le

theorem main_mask_card :
    Fintype.card (Symbol z.grid.common.route.first) = maskCard j := by
  rw [card_symbol, z.grid.common_first]
  rfl

theorem outer_mask_card :
    Fintype.card (Symbol z.grid.pass.outer.first) = maskCard (j+g) := by
  rw [card_symbol, z.grid.outer_first]
  rfl

end BankReady
end Singmaster.Products.Plan
