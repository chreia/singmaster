module

public import Pascal.Decoder.Prime
public import Pascal.Packet.EndpointBank
public import Pascal.Products.ScheduledHelpers

/-!
# Endpoint bank identities for a transport pass

The projected packet decoder works directly with the integral target
and helper matrices. All power, packet and mask indices agree with
the transport schedule.
-/

@[expose] public section

namespace Singmaster.Decoder

open Products (Plan helperGrid)
open Rectangle (interpolation actual primary difference)
open Transport (Pass Route)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p t n m n' m' D o c v : ℕ} [Fact p.Prime]
variable {σ : Plan} {h : Left t n m} {h' : Left t n' m'}
variable {Φ : Planned σ ι (ZMod p) p t m m'}
variable (hw : PlannedBundle σ h h' Φ)
variable (P : Pass D σ.channelCost (σ.packet t) o v)
variable (R : Route D σ.channelCost (σ.packet t) c)
variable (hi : R.first^4 ∣ D) (hf : P.outer.first^4 ∣ D)

include hw

theorem pass_target :
    let z := (σ.target h h').point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D
    let O := actual (ZMod p) z F W (σ.jet t)
    (restoreProbe σ h h' Φ).Target (Subtype.val ∘ P.read hf)
      (P.targetBank R ι hi hf p (σ.packet t) z) σ.errors O O :=
  restored_target hw (P.read hi) (P.read hf) Subtype.val Subtype.val
    (P.targetMatrices R ι (σ.target h h').point) (fun _ _ => 1)

theorem pass_helper {ℓ : ℕ} (hq : 0 < ℓ^2) (hcop : (ℓ^2).Coprime t) :
    let z := (σ.target h h').point
    let w := (helperGrid h h' (Nat.div_le_self m σ.r) (Nat.div_le_self m' σ.r) ℤ hq hcop).point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D
    (restoreProbe σ h h' Φ).Helper (Subtype.val ∘ P.read hf)
      (P.helperBank R ι hi hf p (σ.packet t) ℓ z w) σ.errors (actual (ZMod p) w F W (σ.jet t)) :=
  restored_helper hw (P.read hi) (P.read hf) Subtype.val Subtype.val
    (P.helperMatrices R ι ℓ (σ.target h h').point _) (fun _ _ => 1) hq hcop

theorem pass_sample (s : σ.Prepared h h') (ℓ : Plan.Sample t) :
    let z := (σ.target h h').point
    let w := (s.auxiliary ℓ).point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D
    (restoreProbe σ h h' Φ).Helper (Subtype.val ∘ P.read hf)
      (P.helperBank R ι hi hf p (σ.packet t) ℓ.val z w) σ.errors
      (actual (ZMod p) w F W (σ.jet t)) :=
  pass_helper hw P R hi hf ((Nat.succ_pos _).trans_le (s.modulus ℓ).1) (s.modulus ℓ).2.2

end Singmaster.Decoder
