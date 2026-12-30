module

public import Pascal.Transport.ScheduledWires
public import Pascal.Packet.Stack

/-!
# One packet bank for an arbitrary selection of helpers
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Packet

variable {σ : Plan} {t j g p : ℕ} {n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'}
  {H : Type*} (z : σ.BankReady t j g) (s : σ.Prepared h h')

def stackBank (p : ℕ) [Fact p.Prime] (ν : H → Sample t) :=
  z.grid.pass.stackBank z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    p (channelOrder (heightIndex t) σ.packetIndex) (fun i => (ν i).val)
    (σ.target h h').point (fun i => (s.auxiliary (ν i)).point)

variable [Fact p.Prime]

theorem stack_repair (hp : bits t^3 ≤ p) (ν : H → Sample t) :
    Nonempty ((z.stackBank s p ν).Repair (z.sharedRank p) (z.separateRank p)) :=
  z.grid.pass.stack_repair z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    (z.grid.prefix_estimate (z.nodes_le.trans hp)) (fun i => z.at_helper hp (ν i))
    (z.target_cap s) (fun i => z.helper_cap s (ν i)) (fun i => (s.helper (ν i)).congruent)

theorem stack_error (p : ℕ) [Fact p.Prime] (ν : H → Sample t) (k : ℕ) (i : H)
    (l : Label σ m m') :
    (z.stackBank s p ν).error k (i,l) = (z.auxBank s p (ν i)).error k l := rfl

theorem main_transport (p : ℕ) [Fact p.Prime] (h : Left t n m) (h' : Left t n' m')
    (l : Label σ m m') (y x : z.Wire) :
    (∏ i, (z.mainBank p h h').transport l i (y i) (x i)) =
      (z.mainNum h h' l y x : ZMod p) :=
  z.grid.pass.target_transport z.grid.common.route (Fin σ.blocks)
    z.grid.common_dvd z.grid.outer_dvd _ l y x

theorem aux_transport (p : ℕ) [Fact p.Prime] (ℓ : Sample t)
    (l : Label σ m m') (y x : z.Wire) :
    (∏ i, (z.auxBank s p ℓ).transport l i (y i) (x i)) =
      (z.auxNum s ℓ l y x : ZMod p) :=
  z.grid.pass.helper_transport z.grid.common.route (Fin σ.blocks)
    z.grid.common_dvd z.grid.outer_dvd _ _ l y x

theorem stack_transport (p : ℕ) [Fact p.Prime] (ν : H → Sample t)
    (i : H) (l : Label σ m m') (y x : z.Wire) :
    (∏ j, (z.stackBank s p ν).transport (i,l) j (y j) (x j)) =
      (z.auxNum s (ν i) l y x : ZMod p) :=
  z.aux_transport s p (ν i) l y x

end Singmaster.Products.Plan.BankReady
