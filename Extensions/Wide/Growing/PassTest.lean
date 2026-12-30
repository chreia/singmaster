module

public import Wide.Growing.Endpoints
public import Wide.Growing.Scheduled
public import Wide.Growing.Bank
public import Pascal.Rectangle.PassTest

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

variable {σ : Plan} {t j g p m m' : ℕ}
    {H : Type} [Fact p.Prime]
    {Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m'}
    (z : σ.BankReady t j g) (s : σ.Family t m m')

namespace Rectangle

abbrev stackPointsWide (s : σ.Family t m m') (ν : H → Sample t) :=
  stacked (fun i => s.auxiliary (ν i))

abbrev stackColumnsWide (s : σ.Family t m m') (ν : H → Sample t) :=
  integral (stackPointsWide s ν) (ordinaryRows σ t m m') (ordinaryDiff σ t m m') (σ.jet t)

abbrev stackWiresWide (ν : H → Sample t) := stackMatrices fun i => auxMatricesWide z s (ν i)

end Rectangle

namespace Products.Plan.BankReady

open Rectangle (actual stackPointsWide ordinaryRows ordinaryDiff stack_helper)

theorem decoded_stackWide (hw : Coded s Φ) (ν : H → Sample t) :
    (z.decoderWide s Φ).Helper z.out (z.stackBankWide s p ν) σ.errors
      (actual (ZMod p) (stackPointsWide s ν) (ordinaryRows σ t m m') (ordinaryDiff σ t m m') (σ.jet t)) := by
  apply stack_helper
  exact fun i => z.decoded_auxWide s hw (ν i)

end Products.Plan.BankReady

namespace Rectangle

abbrev outputMatrixWide
    (Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m') :=
  decoderEntry (z.decoderWide s Φ) (Subtype.val : z.OutputMask → Transport.Mask)

abbrev auxErrorWide (p : ℕ) [Fact p.Prime] (ℓ : Sample t) :=
  Cuts.rectangle
    (actual (ZMod p) (s.auxiliary ℓ).point (ordinaryRows σ t m m') (ordinaryDiff σ t m m') (σ.jet t))
    ((z.auxBankWide s p ℓ).error σ.errors)

variable [Fintype (σ.Probes t m m')]

theorem main_testWide (hw : Coded s Φ)
    (a u l b r v : σ.SiteData z.Wire t m m') (i j') :
    cellTest (input z) (output z) (sectionMatrix z p) (outputMatrixWide z s Φ)
        (lowFeaturesWide s) (mainMatricesWide z s) a u l b r v i j' -
      (mainCellWide z s a u l b r v : ZMod p) * (if i = j' then 1 else 0) =
    cellError (input z) (output z) (outputMatrixWide z s Φ)
      (Prices.mainErrorWide z s p) a u l b r v i j' := by
  rw [cellTest_eq,cellError_eq,mainCellWide,cellValue_eq]
  exact test_target (z.decoderWide s Φ) (input z) (output z) Subtype.val Subtype.val
    (z.grid.pass.centersWide (Fin σ.blocks) s.mainShift)
    (mainMatricesWide z s) s.target.point (ordinaryRows σ t m m')
    (ordinaryFirst σ t m m') _ _ _ _ _ _ _ _ (z.decoded_mainWide s hw)

theorem aux_testWide (hw : Coded s Φ) (ℓ : Sample t)
    (a u l b r v : σ.SiteData z.Wire t m m') (i j') :
    cellTest (input z) (output z) (sectionMatrix z p) (outputMatrixWide z s Φ)
      (auxFeaturesWide s ℓ) (auxMatricesWide z s ℓ) a u l b r v i j' =
    cellError (input z) (output z) (outputMatrixWide z s Φ)
      (auxErrorWide z s p ℓ) a u l b r v i j' := by
  rw [cellTest_eq,cellError_eq]
  exact test_helper (z.decoderWide s Φ) (input z) (output z) Subtype.val Subtype.val
    (z.grid.pass.centersWide (Fin σ.blocks) (s.auxShift ℓ))
    (auxMatricesWide z s ℓ) (s.auxiliary ℓ).point (ordinaryRows σ t m m')
    (ordinaryDiff σ t m m') _ _ _ _ _ _ _ _ (z.decoded_auxWide s hw ℓ)

theorem stack_testWide (hw : Coded s Φ) (ν : H → Sample t) (η : H)
    (a u l b r v : σ.SiteData z.Wire t m m') (i j') :
    let tag := fun x : Plan.BankReady.Label σ m m' => (η,x)
    cellTest (input z) (output z) (sectionMatrix z p) (outputMatrixWide z s Φ)
      (auxFeaturesWide s (ν η)) (auxMatricesWide z s (ν η)) a u l b r v i j' =
    cellError (input z) (output z) (outputMatrixWide z s Φ) (Prices.stackErrorWide z s p ν)
      (labelBy tag a) (labelBy tag u) (labelBy tag l)
      (labelBy tag b) (labelBy tag r) (labelBy tag v) i j' :=
  aux_testWide z s hw (ν η) a u l b r v i j'

theorem stack_test_labelledWide (hw : Coded s Φ) (ν : H → Sample t) (η : H)
    (a u l b r v : σ.SiteData z.Wire t m m') (i j') :
    let tag := fun x : Plan.BankReady.Label σ m m' => (η,x)
    cellTest (input z) (output z) (sectionMatrix z p) (outputMatrixWide z s Φ)
      (stackColumnsWide s ν) (stackWiresWide z s ν)
      (labelBy tag a) (labelBy tag u) (labelBy tag l)
      (labelBy tag b) (labelBy tag r) (labelBy tag v) i j' =
    cellError (input z) (output z) (outputMatrixWide z s Φ) (Prices.stackErrorWide z s p ν)
      (labelBy tag a) (labelBy tag u) (labelBy tag l)
      (labelBy tag b) (labelBy tag r) (labelBy tag v) i j' :=
  aux_testWide z s hw (ν η) a u l b r v i j'

end Rectangle
end Singmaster
