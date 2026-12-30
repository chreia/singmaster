module

public import Wide.Growing.Decoder

/-!
# The common decoder on the scheduled packet dimensions
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan.BankReady

open Prices Transport Decoder
open Rectangle (interpolation actual primary difference)

variable {σ : Plan} {t j g p : ℕ} {m m' : ℕ} {s : σ.Family t m m'}
  {D o c v q : ℕ} [Fact p.Prime] {Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m'}

def restoreAtWide (s : σ.Family t m m') (hq : q = σ.packet t)
    (Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m') :
    Operator (Fin σ.blocks) (ZMod p) (ProbeRow σ t m m') (ProbeRow σ t m m')
      p (q*p) (σ.channelCost*q*p) := by
  subst q
  exact restoreProbeWide s Φ

section

variable (hw : Coded s Φ) (hq : q = σ.packet t)
  (P : Pass D σ.channelCost q o v) (R : Route D σ.channelCost q c)
  (hi : R.first^4 ∣ D) (hf : P.outer.first^4 ∣ D)

include hw

theorem main_atWide :
    let Z := s.target.point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D
    let O := actual (ZMod p) Z F W (σ.jet t)
    (restoreAtWide s hq Φ).Target (Subtype.val ∘ P.read hf)
      (P.targetBankWide R (Fin σ.blocks) hi hf p q s.mainShift) σ.errors O O := by
  subst q
  exact (hw.target (P.read hi) (P.read hf) Subtype.val Subtype.val
    (P.targetMatricesWide R (Fin σ.blocks) s.mainShift) (fun _ _ => 1)).primary

theorem aux_atWide (ℓ : Sample t) :
    let w := (s.auxiliary ℓ).point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D
    (restoreAtWide s hq Φ).Helper (Subtype.val ∘ P.read hf)
      (P.helperBankWide R (Fin σ.blocks) hi hf p q ℓ.val s.mainShift (s.auxShift ℓ)) σ.errors
      (actual (ZMod p) w F W (σ.jet t)) := by
  subst q
  exact (hw.helper ℓ (P.read hi) (P.read hf) Subtype.val Subtype.val
    (P.helperMatricesWide R (Fin σ.blocks) ℓ.val s.mainShift (s.auxShift ℓ))
    (fun _ _ => 1)).project _

end

variable (z : σ.BankReady t j g) (s : σ.Family t m m')

def decoderWide (s : σ.Family t m m')
    (Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m') :=
  restoreAtWide s z.order_eq Φ

theorem decoded_mainWide (hw : Coded s Φ) :
    let Z := s.target.point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D
    let O := actual (ZMod p) Z F W (σ.jet t)
    (z.decoderWide s Φ).Target z.out (z.mainBankWide s p) σ.errors O O :=
  main_atWide hw z.order_eq z.grid.pass z.grid.common.route z.grid.common_dvd z.grid.outer_dvd

theorem decoded_auxWide (hw : Coded s Φ) (ℓ : Sample t) :
    let w := (s.auxiliary ℓ).point
    let F := interpolation (σ.labels m) (σ.labels m') (σ.jet t)
    let W := difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D
    (z.decoderWide s Φ).Helper z.out (z.auxBankWide s p ℓ) σ.errors
      (actual (ZMod p) w F W (σ.jet t)) :=
  aux_atWide hw z.order_eq z.grid.pass z.grid.common.route z.grid.common_dvd z.grid.outer_dvd ℓ

end Singmaster.Products.Plan.BankReady
