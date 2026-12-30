module

public import Pascal.Decoder.Plan

/-!
# The square decoder on a prepared plan

The projected map acts on the probe row and the packet. The target
identity then reproduces exactly the original ordinary fourth leg,
and the same map annuls each clean helper.
-/

@[expose] public section

namespace Singmaster.Decoder

open Products (Plan Probe castMatrix helperGrid)
open Rectangle (Label interpolation actual raw primary difference)
open Transport (Mask)
open Packet (packetBank)

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {p t n m n' m' : ℕ} [Fact p.Prime] [CharP K p]
variable {σ : Plan} {h : Left t n m} {h' : Left t n' m'}
variable {Φ : Planned σ ι K p t m m'}

abbrev ProbeRow (σ : Plan) (t m m' : ℕ) :=
  Probe (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D

abbrev ProbeOperator (σ : Plan) (ι K : Type) [Field K] (p t m m' : ℕ) :=
  Operator ι K (ProbeRow σ t m m') (ProbeRow σ t m m') p (σ.packet t*p)
    (σ.channelCost*σ.packet t*p)

noncomputable def restoreProbe (σ : Plan) (h : Left t n m) (h' : Left t n' m')
    (Φ : Planned σ ι K p t m m') : ProbeOperator σ ι K p t m m' :=
  Φ.project (castMatrix K (raw (σ.target h h').point
    (primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D) (σ.jet t)))

variable {I O R S : Type}
variable (hw : PlannedBundle σ h h' Φ)
variable (input : I → R) (output : O → S) (source : R → Mask) (base : S → Mask)
variable (Z : Label (σ.labels m) (σ.labels m') → Channel ι → Matrix O I ℤ)
variable (c : Label (σ.labels m) (σ.labels m') → Channel ι → K)

include hw

theorem restored_target :
    let z := (σ.target h h').point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D
    (restoreProbe σ h h' Φ).Target (base ∘ output)
      (packetBank p (σ.channelCost*σ.packet t*p) (σ.packet t*p) K
        input output source (shifted ι z base) Z c) σ.errors
      (actual K z F W (σ.jet t)) (actual K z F W (σ.jet t)) :=
  (hw.target input output source base Z c).primary

theorem restored_helper {q : ℕ} (hq : 0 < q) (hcop : q.Coprime t) :
    let z := (helperGrid h h' (Nat.div_le_self m σ.r) (Nat.div_le_self m' σ.r) ℤ hq hcop).point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D
    (restoreProbe σ h h' Φ).Helper (base ∘ output)
      (packetBank p (σ.channelCost*σ.packet t*p) (σ.packet t*p) K
        input output source (shifted ι z base) Z c) σ.errors
      (actual K z F W (σ.jet t)) :=
  (hw.helper hq hcop input output source base Z c).project _

end Singmaster.Decoder
