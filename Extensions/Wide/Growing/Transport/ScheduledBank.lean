module

public import Wide.Growing.Family
public import Wide.Growing.Transport.EndpointHeight

/-!
# Scheduled packet banks for a family of channel shifts
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Packet

variable {σ : Plan} {t j g p : ℕ} {m m' : ℕ}
  (z : σ.BankReady t j g) (s : σ.Family t m m')

theorem target_capWide (i : Label σ m m') (k : Channels σ) :
    (s.mainShift i k).natAbs ≤ z.grid.pass.middle.last := by
  rw [z.grid.middle_last]
  exact s.main_cap i k

theorem helper_capWide (ℓ : Sample t) (i : Label σ m m') (k : Channels σ) :
    (s.auxShift ℓ i k).natAbs ≤ z.grid.pass.middle.first := by
  rw [z.grid.middle_first]
  exact s.aux_cap ℓ i k

def mainNumWide :=
  z.grid.pass.targetNumWide z.grid.common.route (Fin σ.blocks) s.mainShift

def auxNumWide (ℓ : Sample t) := z.grid.pass.helperNumWide z.grid.common.route (Fin σ.blocks)
    ℓ.val s.mainShift (s.auxShift ℓ)

variable [Fact p.Prime]

def mainBankWide (p : ℕ) [Fact p.Prime] :=
  z.grid.pass.targetBankWide z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    p (channelOrder (heightIndex t) σ.packetIndex) s.mainShift

def auxBankWide (p : ℕ) [Fact p.Prime] (ℓ : Sample t) :=
  z.grid.pass.helperBankWide z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    p (channelOrder (heightIndex t) σ.packetIndex) ℓ.val s.mainShift (s.auxShift ℓ)

include s

theorem padded_denominatorWide (hp : bits t^3 ≤ p) :
    z.grid.pass.helperDen ≤ 2^z.grid.helperBits := by
  obtain ⟨ℓ⟩ := s.sample_nonempty
  exact z.grid.pass.denominator_bound (z.at_helper hp ℓ)

theorem main_repairWide (hp : bits t^3 ≤ p) :
    Nonempty ((z.mainBankWide s p).Repair (z.sharedRank p) (z.separateRank p)) :=
  let hn := z.nodes_le.trans hp
  z.grid.pass.target_repairWide z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    (z.grid.prefix_estimate hn) (fun _ => z.grid.target_estimate hn)
    (z.padded_denominatorWide s hp) (z.target_capWide s)

theorem aux_repairWide (hp : bits t^3 ≤ p) (ℓ : Sample t) :
    Nonempty ((z.auxBankWide s p ℓ).Repair (z.sharedRank p) (z.separateRank p)) :=
  z.grid.pass.helper_repairWide z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    (z.grid.prefix_estimate (z.nodes_le.trans hp)) (z.at_helper hp ℓ)
    (z.target_capWide s) (z.helper_capWide s ℓ) (s.shift_congruent ℓ)

end Singmaster.Products.Plan.BankReady
