module

public import Pascal.Rectangle.Scheduled
public import Wide.Growing.Transport.Main
public import Wide.Growing.Expense

/-!
# Integer letters for families of channel shifts

Polynomial features use the ordinary four coordinates at each center.
The attached matrices use the shift assigned to each transport channel.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products Decoder
open Products.Plan (BankReady Sample)

variable {σ : Plan} {t j g m m' : ℕ}
  (z : σ.BankReady t j g) (s : σ.Family t m m')

abbrev mainMatricesWide :=
  z.grid.pass.targetMatricesWide z.grid.common.route (Fin σ.blocks) s.mainShift

abbrev auxMatricesWide (ℓ : Sample t) :=
  z.grid.pass.helperMatricesWide z.grid.common.route (Fin σ.blocks) ℓ.val
    s.mainShift (s.auxShift ℓ)

abbrev lowFeaturesWide :=
  integral s.target.point (interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D) (σ.jet t)

abbrev mainCellWide :=
  cellValue (input z) (output z) (lowFeaturesWide s) (mainMatricesWide z s)

abbrev highFeaturesWide :=
  integral s.target.point (interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D) (σ.jet t)

abbrev differenceCellWide :=
  cellValue (input z) (output z) (highFeaturesWide s) (mainMatricesWide z s)

abbrev auxFeaturesWide (ℓ : Sample t) :=
  integral (s.auxiliary ℓ).point (interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D) (σ.jet t)

abbrev auxCellWide (ℓ : Sample t) :=
  cellValue (input z) (output z) (auxFeaturesWide s ℓ) (auxMatricesWide z s ℓ)

theorem main_moduloWide :
    Modulo (σ.guaranteedPower t)
      (masked (input z) (output z) (highFeaturesWide s) (mainMatricesWide z s))
      (masked (input z) (output z) (lowFeaturesWide s) (mainMatricesWide z s)) :=
  low_congruence _ _ s.center

theorem aux_moduloWide (ℓ : Sample t) :
    Modulo ℓ.val
      (masked (input z) (output z) (auxFeaturesWide s ℓ) (auxMatricesWide z s ℓ))
      (masked (input z) (output z) (highFeaturesWide s) (mainMatricesWide z s)) :=
  high_congruence _ _ (s.helper ℓ) (z.congruentWide s ℓ)

theorem main_neWide : ∃ x, mainCellWide z s x x x x x x ≠ 0 := by
  have : Nonempty z.grid.pass.Index := Fintype.card_pos_iff.mp z.grid.index_pos
  exact cellValue_ne (low_ne _ _
    (z.grid.pass.targetLayersWide z.grid.common.route (Fin σ.blocks) s.mainShift)
    z.denominator_pos (Nat.succ_pos _) (Nat.succ_pos _) s.shape s.center)

theorem difference_neWide : ∃ x, differenceCellWide z s x x x x x x ≠ 0 := by
  have : Nonempty z.grid.pass.Index := Fintype.card_pos_iff.mp z.grid.index_pos
  exact cellValue_ne (high_ne _ _
    (z.grid.pass.targetLayersWide z.grid.common.route (Fin σ.blocks) s.mainShift)
    z.denominator_pos (Nat.succ_pos _) (Nat.succ_pos _) s.shape s.center)

theorem aux_neWide (ℓ : Sample t) : ∃ x, auxCellWide z s ℓ x x x x x x ≠ 0 := by
  have : Nonempty z.grid.pass.Index := Fintype.card_pos_iff.mp z.grid.index_pos
  exact cellValue_ne (helper_ne _ _
    (z.grid.pass.helperLayersWide z.grid.common.route (Fin σ.blocks) ℓ.val
      s.mainShift (s.auxShift ℓ))
    z.denominator_pos (Nat.succ_pos _) (Nat.succ_pos _) s.shape (s.helper ℓ))

theorem main_castWide (a u l b r v) :
    (differenceCellWide z s a u l b r v : ZMod (σ.guaranteedPower t)) =
    (mainCellWide z s a u l b r v : ZMod (σ.guaranteedPower t)) :=
  (main_moduloWide z s).cell _ _ _ _ _ _

theorem aux_castWide (ℓ : Sample t) (a u l b r v) :
    (auxCellWide z s ℓ a u l b r v : ZMod ℓ.val) =
    (differenceCellWide z s a u l b r v : ZMod ℓ.val) :=
  (aux_moduloWide z s ℓ).cell _ _ _ _ _ _

variable [Fintype (σ.Probes t m m')]

theorem main_smallWide (a u l b r v) :
    |(mainCellWide z s a u l b r v : ℝ)| ≤
      Real.exp (Real.log (s.lowLetter z.mainBound)) :=
  Bounded.cell (low_bound (input z) (output z) (g := s.target)
    (Z := mainMatricesWide z s) (z.main_entryWide s)) _ _ _ _ _ _

theorem difference_smallWide (a u l b r v) :
    |(differenceCellWide z s a u l b r v : ℝ)| ≤
      Real.exp (Real.log (s.highLetter z.mainBound)) :=
  Bounded.cell (high_bound (input z) (output z) (g := s.target)
    (Z := mainMatricesWide z s) (z.main_entryWide s)) _ _ _ _ _ _

theorem aux_smallWide (ℓ : Sample t) (a u l b r v) :
    |(auxCellWide z s ℓ a u l b r v : ℝ)| ≤
      Real.exp (Real.log (s.helperLetter z.auxBound)) :=
  Bounded.cell ((high_bound (input z) (output z) (g := s.auxiliary ℓ)
    (Z := auxMatricesWide z s ℓ) (z.aux_entryWide s ℓ)).mono (s.helperLetter_le ℓ _)) _ _ _ _ _ _

end Singmaster.Rectangle
