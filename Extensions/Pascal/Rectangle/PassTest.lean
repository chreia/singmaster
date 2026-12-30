module

public import Pascal.Rectangle.Scheduled
public import Pascal.Transport.ScheduledDecoder

/-!
# The actual test coefficients of a scheduled pass

Both identities use one square operator. The main identity reproduces
the initial integer letter paired with the small packet diagonal.
On a subfamily of helpers the center and the helper label occur in
one middle index, as in the three rank estimates.
-/

@[expose] public section

noncomputable section
namespace Singmaster
open Products Decoder Prices
open Products.Plan (Sample)

variable {σ : Plan} {t j g p n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'}
    {H : Type} [Fact p.Prime]
    {Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m'}
    (z : σ.BankReady t j g) (s : σ.Prepared h h')

namespace Rectangle

abbrev ordinaryRows (σ : Plan) (t m m' : ℕ) :=
  interpolation (σ.labels m) (σ.labels m') (σ.jet t)

abbrev ordinaryFirst (σ : Plan) (t m m' : ℕ) :=
  primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D

abbrev ordinaryDiff (σ : Plan) (t m m' : ℕ) :=
  difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
    (σ.power t) (σ.jet t) σ.C σ.D

abbrev stackPoints (s : σ.Prepared h h') (ν : H → Sample t) :=
  stacked (fun i => s.auxiliary (ν i))

abbrev stackColumns (s : σ.Prepared h h') (ν : H → Sample t) :=
  integral (stackPoints s ν) (ordinaryRows σ t m m') (ordinaryDiff σ t m m') (σ.jet t)

abbrev stackWires (ν : H → Sample t) := stackMatrices fun i => auxMatrices z s (ν i)

end Rectangle

namespace Products.Plan.BankReady

open Rectangle (actual stackPoints ordinaryRows ordinaryDiff stack_helper)

theorem decoded_stack (hw : PlannedBundle σ h h' Φ) (ν : H → Sample t) :
    (z.decoder h h' Φ).Helper z.out (z.stackBank s p ν) σ.errors
      (actual (ZMod p) (stackPoints s ν) (ordinaryRows σ t m m') (ordinaryDiff σ t m m') (σ.jet t)) := by
  apply stack_helper
  exact fun i => z.decoded_aux s hw (ν i)

end Products.Plan.BankReady

namespace Rectangle

abbrev sectionMatrix (z : σ.BankReady t j g) (p : ℕ) [Fact p.Prime] :=
  let q := channelOrder (heightIndex t) σ.packetIndex
  sectionEntry (Fin σ.blocks) p (σ.channelCost*q*p) (q*p) (ZMod p)
    (Subtype.val : z.InputMask → Transport.Mask)

abbrev outputMatrix (h : Left t n m) (h' : Left t n' m')
    (Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m') :=
  decoderEntry (z.decoder h h' Φ) (Subtype.val : z.OutputMask → Transport.Mask)

abbrev mainError (p : ℕ) [Fact p.Prime] (h : Left t n m) (h' : Left t n' m') :=
  Cuts.rectangle
    (actual (ZMod p) (σ.target h h').point (ordinaryRows σ t m m') (ordinaryFirst σ t m m') (σ.jet t))
    ((z.mainBank p h h').error σ.errors)

abbrev auxError (p : ℕ) [Fact p.Prime] (ℓ : Sample t) :=
  Cuts.rectangle
    (actual (ZMod p) (s.auxiliary ℓ).point (ordinaryRows σ t m m') (ordinaryDiff σ t m m') (σ.jet t))
    ((z.auxBank s p ℓ).error σ.errors)

abbrev stackError (p : ℕ) [Fact p.Prime] (ν : H → Sample t) :=
  Cuts.rectangle
    (actual (ZMod p) (stackPoints s ν) (ordinaryRows σ t m m') (ordinaryDiff σ t m m') (σ.jet t))
    ((z.stackBank s p ν).error σ.errors)

variable [Fintype (σ.Probes t m m')]

theorem main_test (hw : PlannedBundle σ h h' Φ)
    (a u l b r v : σ.SiteData z.Wire t m m') (i j') :
    cellTest (input z) (output z) (sectionMatrix z p) (outputMatrix z h h' Φ)
        (lowFeatures σ h h') (mainMatrices z h h') a u l b r v i j' -
      (mainCell z h h' a u l b r v : ZMod p) * (if i = j' then 1 else 0) =
    cellError (input z) (output z) (outputMatrix z h h' Φ)
      (mainError z p h h') a u l b r v i j' := by
  rw [cellTest_eq,cellError_eq,mainCell,cellValue_eq]
  exact test_target (z.decoder h h' Φ) (input z) (output z) Subtype.val Subtype.val
    (z.grid.pass.centers (Fin σ.blocks) (σ.target h h').point)
    (mainMatrices z h h') (σ.target h h').point (ordinaryRows σ t m m')
    (ordinaryFirst σ t m m') _ _ _ _ _ _ _ _ (z.decoded_main hw)

theorem aux_test (hw : PlannedBundle σ h h' Φ) (ℓ : Sample t)
    (a u l b r v : σ.SiteData z.Wire t m m') (i j') :
    cellTest (input z) (output z) (sectionMatrix z p) (outputMatrix z h h' Φ)
      (auxFeatures s ℓ) (auxMatrices z s ℓ) a u l b r v i j' =
    cellError (input z) (output z) (outputMatrix z h h' Φ)
      (auxError z s p ℓ) a u l b r v i j' := by
  rw [cellTest_eq,cellError_eq]
  exact test_helper (z.decoder h h' Φ) (input z) (output z) Subtype.val Subtype.val
    (z.grid.pass.centers (Fin σ.blocks) (s.auxiliary ℓ).point)
    (auxMatrices z s ℓ) (s.auxiliary ℓ).point (ordinaryRows σ t m m')
    (ordinaryDiff σ t m m') _ _ _ _ _ _ _ _ (z.decoded_aux s hw ℓ)

theorem stack_test (hw : PlannedBundle σ h h' Φ) (ν : H → Sample t) (η : H)
    (a u l b r v : σ.SiteData z.Wire t m m') (i j') :
    let tag := fun x : Plan.BankReady.Label σ m m' => (η,x)
    cellTest (input z) (output z) (sectionMatrix z p) (outputMatrix z h h' Φ)
      (auxFeatures s (ν η)) (auxMatrices z s (ν η)) a u l b r v i j' =
    cellError (input z) (output z) (outputMatrix z h h' Φ) (stackError z s p ν)
      (labelBy tag a) (labelBy tag u) (labelBy tag l)
      (labelBy tag b) (labelBy tag r) (labelBy tag v) i j' :=
  aux_test z s hw (ν η) a u l b r v i j'

def sampleSubset {J : Finset ℕ} (hj : J ⊆ samplePrimes t) (i : J) : Sample t :=
  ⟨i.val,hj i.property⟩

theorem stack_test_labelled (hw : PlannedBundle σ h h' Φ) (ν : H → Sample t) (η : H)
    (a u l b r v : σ.SiteData z.Wire t m m') (i j') :
    let tag := fun x : Plan.BankReady.Label σ m m' => (η,x)
    cellTest (input z) (output z) (sectionMatrix z p) (outputMatrix z h h' Φ)
      (stackColumns s ν) (stackWires z s ν)
      (labelBy tag a) (labelBy tag u) (labelBy tag l)
      (labelBy tag b) (labelBy tag r) (labelBy tag v) i j' =
    cellError (input z) (output z) (outputMatrix z h h' Φ) (stackError z s p ν)
      (labelBy tag a) (labelBy tag u) (labelBy tag l)
      (labelBy tag b) (labelBy tag r) (labelBy tag v) i j' :=
  aux_test z s hw (ν η) a u l b r v i j'

end Rectangle
end Singmaster
