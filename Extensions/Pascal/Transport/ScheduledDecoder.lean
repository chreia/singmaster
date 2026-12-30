module

public import Pascal.Transport.ScheduledStack
public import Pascal.Decoder.Endpoints

/-!
# The decoder on the scheduled packet dimensions
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Decoder
open Rectangle (interpolation actual primary difference)

variable {σ : Plan} {t j g p : ℕ} {n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'}
  {D o c v q : ℕ} [Fact p.Prime] {Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m'}

def restoreAt (h : Left t n m) (h' : Left t n' m') (hq : q = σ.packet t)
    (Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m') :
    Operator (Fin σ.blocks) (ZMod p) (ProbeRow σ t m m') (ProbeRow σ t m m')
      p (q*p) (σ.channelCost*q*p) := by
  subst q
  exact restoreProbe σ h h' Φ

section

variable (hw : PlannedBundle σ h h' Φ) (hq : q = σ.packet t)
  (P : Pass D σ.channelCost q o v) (R : Route D σ.channelCost q c)
  (hi : R.first^4 ∣ D) (hf : P.outer.first^4 ∣ D)

include hw

theorem main_at :
    let Z := (σ.target h h').point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D
    let O := actual (ZMod p) Z F W (σ.jet t)
    (restoreAt h h' hq Φ).Target (Subtype.val ∘ P.read hf)
      (P.targetBank R (Fin σ.blocks) hi hf p q Z) σ.errors O O := by
  subst q
  exact pass_target hw P R hi hf

theorem aux_at (s : σ.Prepared h h') (ℓ : Sample t) :
    let Z := (σ.target h h').point
    let w := (s.auxiliary ℓ).point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D
    (restoreAt h h' hq Φ).Helper (Subtype.val ∘ P.read hf)
      (P.helperBank R (Fin σ.blocks) hi hf p q ℓ.val Z w) σ.errors
      (actual (ZMod p) w F W (σ.jet t)) := by
  subst q
  exact pass_sample hw P R hi hf s ℓ

end

variable (z : σ.BankReady t j g) (s : σ.Prepared h h')

def out : z.grid.pass.Index → Mask :=
  Subtype.val ∘ z.grid.pass.read z.grid.outer_dvd

def decoder (h : Left t n m) (h' : Left t n' m')
    (Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m') :=
  restoreAt h h' z.order_eq Φ

theorem decoded_main (hw : PlannedBundle σ h h' Φ) :
    let Z := (σ.target h h').point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D
    let O := actual (ZMod p) Z F W (σ.jet t)
    (z.decoder h h' Φ).Target z.out (z.mainBank p h h') σ.errors O O :=
  main_at hw z.order_eq z.grid.pass z.grid.common.route z.grid.common_dvd z.grid.outer_dvd

theorem decoded_aux (hw : PlannedBundle σ h h' Φ) (ℓ : Sample t) :
    let w := (s.auxiliary ℓ).point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D
    (z.decoder h h' Φ).Helper z.out (z.auxBank s p ℓ) σ.errors
      (actual (ZMod p) w F W (σ.jet t)) :=
  aux_at hw z.order_eq z.grid.pass z.grid.common.route z.grid.common_dvd z.grid.outer_dvd s ℓ

end Singmaster.Products.Plan.BankReady
