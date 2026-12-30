module

public import Pascal.Transport.ScheduledBank

/-!
# Bounds for the integer matrices before choosing a certificate prime

The bit bounds are statements about the same integer matrices for all
primes. For the proof, a field of any sufficiently large characteristic
supplies the two-sided estimate on the underlying layers.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Packet

variable {σ : Plan} {t j g : ℕ} {n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'}
  (z : σ.BankReady t j g) (s : σ.Prepared h h')

def mainBits := z.grid.commonBits + (z.grid.targetBits + z.grid.helperBits)
def auxBits := z.grid.commonBits + z.grid.helperBits

def mainBound := 2^(σ.channels * z.mainBits)
def auxBound := 2^(σ.channels * z.auxBits)

theorem mainBound_pos : 0 < z.mainBound := Nat.pow_pos (by decide)
theorem auxBound_pos : 0 < z.auxBound := Nat.pow_pos (by decide)

theorem mainBits_le :
    z.mainBits ≤ transportCost σ.channelCost j g * σ.packet t * depth t σ.v := by
  rw [← z.order_eq]
  exact z.grid.target_total

theorem auxBits_le :
    z.auxBits ≤ transportCost σ.channelCost j g * σ.packet t * depth t (σ.v+σ.R) := by
  rw [← z.order_eq]
  exact z.grid.helper_total

include z in
theorem decoder_size (p : ℕ) :
    4*(channelOrder (heightIndex t) σ.packetIndex*p) = σ.jet t*p ∧
    channelOrder (heightIndex t) σ.packetIndex*p + σ.C*σ.power t*p =
      σ.channelCost*channelOrder (heightIndex t) σ.packetIndex*p := by
  rw [z.order_eq]
  exact z.ready.packet_size p

include s

theorem main_rows (l : Label σ m m') (y : z.Wire) :
    ∑ x, (z.mainNum h h' l y x).natAbs ≤ z.mainBound := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (bits t^3)
  let _ : Fact p.Prime := ⟨hpr⟩
  have hn := z.nodes_le.trans hp
  have h₁ := z.grid.pass.target_rows z.grid.common.route (Fin σ.blocks) z.grid.common_dvd
    (z.grid.prefix_estimate hn) (fun _ => z.grid.target_estimate hn)
    (z.padded_denominator s hp) (z.target_cap s) l y
  rw [channel_count, Nat.mul_comm _ σ.channels] at h₁
  exact h₁

theorem aux_rows (ℓ : Sample t) (l : Label σ m m') (y : z.Wire) :
    ∑ x, (z.auxNum s ℓ l y x).natAbs ≤ z.auxBound := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (bits t^3)
  let _ : Fact p.Prime := ⟨hpr⟩
  have h₁ := z.grid.pass.helper_rows z.grid.common.route (Fin σ.blocks) z.grid.common_dvd
    (z.grid.prefix_estimate (z.nodes_le.trans hp)) (z.at_helper hp ℓ)
    (z.target_cap s) (z.helper_cap s ℓ) (s.helper ℓ).congruent l y
  rw [channel_count, Nat.mul_comm _ σ.channels] at h₁
  exact h₁

theorem main_entry (l : Label σ m m') (y x : z.Wire) :
    (z.mainNum h h' l y x).natAbs ≤ z.mainBound :=
  (Finset.single_le_sum (f := fun k => (z.mainNum h h' l y k).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans (z.main_rows s l y)

theorem aux_entry (ℓ : Sample t) (l : Label σ m m') (y x : z.Wire) :
    (z.auxNum s ℓ l y x).natAbs ≤ z.auxBound :=
  (Finset.single_le_sum (f := fun k => (z.auxNum s ℓ l y k).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans (z.aux_rows s ℓ l y)

theorem congruent (ℓ : Sample t) (l : Label σ m m') (y x : z.Wire) :
    z.auxNum s ℓ l y x ≡ z.mainNum h h' l y x [ZMOD (ℓ.val : ℤ)] := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (bits t^3)
  let _ : Fact p.Prime := ⟨hpr⟩
  exact z.grid.pass.helper_congruent z.grid.common.route (Fin σ.blocks)
    (z.target_coprime ℓ) (z.at_helper hp ℓ) (z.target_cap s) (z.helper_cap s ℓ)
    (s.helper ℓ).congruent l y x

end Singmaster.Products.Plan.BankReady
