module

public import Pascal.Transport.ScheduledInverse
public import Wide.Growing.Transport.ScheduledBank

/-!
# Two-sided recovery of the varying transport wires
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Packet

variable {σ : Plan} {t j g p : ℕ} {m m' : ℕ}
  (z : σ.BankReady t j g) (s : σ.Family t m m')

def mainInvWide (K : Type*) [Field K] :=
  wireInv K (z.grid.pass.targetLayersWide z.grid.common.route (Fin σ.blocks) s.mainShift)

def auxInvWide (K : Type*) [Field K] (ℓ : Sample t) :=
  wireInv K (z.grid.pass.helperLayersWide z.grid.common.route (Fin σ.blocks) ℓ.val
    s.mainShift (s.auxShift ℓ))

variable {K : Type*} [Field K]

theorem main_leftWide (hd : (z.denominator : K) ≠ 0)
    (l : Label σ m m') (x' x : z.Wire) :
    ∑ y, z.mainInvWide s K l x' y * (z.mainNumWide s l y x : K) =
      if x'=x then 1 else 0 :=
  z.grid.pass.target_leftWide z.grid.common.route (Fin σ.blocks) s.mainShift hd l x' x

theorem aux_leftWide (ℓ : Sample t) (hd : (z.denominator : K) ≠ 0)
    (l : Label σ m m') (x' x : z.Wire) :
    ∑ y, z.auxInvWide s K ℓ l x' y * (z.auxNumWide s ℓ l y x : K) =
      if x'=x then 1 else 0 :=
  z.grid.pass.helper_leftWide z.grid.common.route (Fin σ.blocks) ℓ.val
    s.mainShift (s.auxShift ℓ) hd l x' x

theorem main_rightWide (hd : (z.denominator : K) ≠ 0)
    (l : Label σ m m') (y' y : z.Wire) :
    ∑ x, (z.mainNumWide s l y' x : K) * z.mainInvWide s K l x y =
      if y'=y then 1 else 0 :=
  wire_right (z.grid.pass.targetLayersWide z.grid.common.route (Fin σ.blocks)
    s.mainShift) hd l y' y

theorem aux_rightWide (ℓ : Sample t) (hd : (z.denominator : K) ≠ 0)
    (l : Label σ m m') (y' y : z.Wire) :
    ∑ x, (z.auxNumWide s ℓ l y' x : K) * z.auxInvWide s K ℓ l x y =
      if y'=y then 1 else 0 :=
  wire_right (z.grid.pass.helperLayersWide z.grid.common.route (Fin σ.blocks) ℓ.val
    s.mainShift (s.auxShift ℓ)) hd l y' y

end Singmaster.Products.Plan.BankReady
