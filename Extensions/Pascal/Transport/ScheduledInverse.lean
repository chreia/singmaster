module

public import Pascal.Transport.ScheduledDecoder

/-!
# Recovering the input from a scheduled wire

All target and helper wires use the same denominator. It is nonzero
over the rationals and after reduction at any sufficiently large prime.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Packet

variable {σ : Plan} {t j g p : ℕ} {n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'}
  (z : σ.BankReady t j g) (s : σ.Prepared h h')

theorem denominator_rat : (z.denominator : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr z.denominator_pos.ne'

theorem denominator_prime [Fact p.Prime] (hp : z.denominator < p) :
    (z.denominator : ZMod p) ≠ 0 :=
  z.grid.pass.transferDen_prime z.grid.common.route hp

theorem denominator_sample (ℓ : Sample t) : ℓ.val.Coprime z.denominator :=
  (z.grid.common.coprime (z.sim_prime ℓ) (z.sim_large ℓ)).mul_right (z.helper_coprime ℓ)

def mainInv (K : Type*) [Field K] (h : Left t n m) (h' : Left t n' m') :=
  wireInv K (z.grid.pass.targetLayers z.grid.common.route (Fin σ.blocks) (σ.target h h').point)

def auxInv (K : Type*) [Field K] (ℓ : Sample t) :=
  wireInv K (z.grid.pass.helperLayers z.grid.common.route (Fin σ.blocks) ℓ.val
    (σ.target h h').point (s.auxiliary ℓ).point)

variable {K : Type*} [Field K]

theorem main_left (h : Left t n m) (h' : Left t n' m') (hd : (z.denominator : K) ≠ 0)
    (l : Label σ m m') (x' x : z.Wire) :
    ∑ y, z.mainInv K h h' l x' y * (z.mainNum h h' l y x : K) =
      if x'=x then 1 else 0 :=
  z.grid.pass.target_left z.grid.common.route (Fin σ.blocks) (σ.target h h').point hd l x' x

theorem aux_left (ℓ : Sample t) (hd : (z.denominator : K) ≠ 0)
    (l : Label σ m m') (x' x : z.Wire) :
    ∑ y, z.auxInv s K ℓ l x' y * (z.auxNum s ℓ l y x : K) =
      if x'=x then 1 else 0 :=
  z.grid.pass.helper_left z.grid.common.route (Fin σ.blocks) ℓ.val
    (σ.target h h').point (s.auxiliary ℓ).point hd l x' x

theorem main_right (h : Left t n m) (h' : Left t n' m') (hd : (z.denominator : K) ≠ 0)
    (l : Label σ m m') (y' y : z.Wire) :
    ∑ x, (z.mainNum h h' l y' x : K) * z.mainInv K h h' l x y =
      if y'=y then 1 else 0 :=
  wire_right (z.grid.pass.targetLayers z.grid.common.route (Fin σ.blocks)
    (σ.target h h').point) hd l y' y

theorem aux_right (ℓ : Sample t) (hd : (z.denominator : K) ≠ 0)
    (l : Label σ m m') (y' y : z.Wire) :
    ∑ x, (z.auxNum s ℓ l y' x : K) * z.auxInv s K ℓ l x y =
      if y'=y then 1 else 0 :=
  wire_right (z.grid.pass.helperLayers z.grid.common.route (Fin σ.blocks) ℓ.val
    (σ.target h h').point (s.auxiliary ℓ).point) hd l y' y

end Singmaster.Products.Plan.BankReady
