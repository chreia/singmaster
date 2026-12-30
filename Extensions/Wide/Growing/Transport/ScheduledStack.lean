module

public import Wide.Growing.Transport.ScheduledWires
public import Wide.Growing.Transport.Stack

/-!
# A shared repair for any selection of helper families
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Packet

variable {σ : Plan} {t j g p : ℕ} {m m' : ℕ}
  {H : Type*} (z : σ.BankReady t j g) (s : σ.Family t m m')

def stackBankWide (p : ℕ) [Fact p.Prime] (ν : H → Sample t) :=
  z.grid.pass.stackBankWide z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    p (channelOrder (heightIndex t) σ.packetIndex) (fun i => (ν i).val)
    s.mainShift (fun i => s.auxShift (ν i))

variable [Fact p.Prime]

theorem stack_repairWide (hp : bits t^3 ≤ p) (ν : H → Sample t) :
    Nonempty ((z.stackBankWide s p ν).Repair (z.sharedRank p) (z.separateRank p)) :=
  z.grid.pass.stack_repairWide z.grid.common.route (Fin σ.blocks) z.grid.common_dvd z.grid.outer_dvd
    (z.grid.prefix_estimate (z.nodes_le.trans hp)) (fun i => z.at_helper hp (ν i))
    (z.target_capWide s) (fun i => z.helper_capWide s (ν i)) (fun i => s.shift_congruent (ν i))

theorem stack_errorWide (p : ℕ) [Fact p.Prime] (ν : H → Sample t) (k : ℕ) (i : H)
    (l : Label σ m m') :
    (z.stackBankWide s p ν).error k (i,l) = (z.auxBankWide s p (ν i)).error k l := rfl

theorem main_transportWide (p : ℕ) [Fact p.Prime]
    (l : Label σ m m') (y x : z.Wire) :
    (∏ i, (z.mainBankWide s p).transport l i (y i) (x i)) =
      (z.mainNumWide s l y x : ZMod p) :=
  z.grid.pass.target_transportWide z.grid.common.route (Fin σ.blocks)
    z.grid.common_dvd z.grid.outer_dvd _ l y x

theorem aux_transportWide (p : ℕ) [Fact p.Prime] (ℓ : Sample t)
    (l : Label σ m m') (y x : z.Wire) :
    (∏ i, (z.auxBankWide s p ℓ).transport l i (y i) (x i)) =
      (z.auxNumWide s ℓ l y x : ZMod p) :=
  z.grid.pass.helper_transportWide z.grid.common.route (Fin σ.blocks)
    z.grid.common_dvd z.grid.outer_dvd _ _ l y x

theorem stack_transportWide (p : ℕ) [Fact p.Prime] (ν : H → Sample t)
    (i : H) (l : Label σ m m') (y x : z.Wire) :
    (∏ j, (z.stackBankWide s p ν).transport (i,l) j (y j) (x j)) =
      (z.auxNumWide s (ν i) l y x : ZMod p) :=
  z.aux_transportWide s p (ν i) l y x

end Singmaster.Products.Plan.BankReady
