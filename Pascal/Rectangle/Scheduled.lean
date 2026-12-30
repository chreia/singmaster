module

public import Pascal.Rectangle.Cell
public import Pascal.Transport.ScheduledWires
public import Pascal.Packet.Stack

/-!
# The literal integer letters of a prepared pair

All ordinary indices are constant across the full sample family.
A helper label can later be restricted to any subfamily.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products Decoder
open Products.Plan (BankReady Sample)

variable {σ : Plan} {t j g n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'}
  (z : σ.BankReady t j g) (s : σ.Prepared h h')

abbrev input := z.grid.pass.read z.grid.common_dvd
abbrev output := z.grid.pass.read z.grid.outer_dvd

def readIn (x : z.Wire) := input z ∘ x
def readOut (y : z.Wire) := output z ∘ y

abbrev mainMatrices (h : Left t n m) (h' : Left t n' m') :=
  z.grid.pass.targetMatrices z.grid.common.route (Fin σ.blocks) (σ.target h h').point

abbrev auxMatrices (ℓ : Sample t) :=
  z.grid.pass.helperMatrices z.grid.common.route (Fin σ.blocks) ℓ.val
    (σ.target h h').point (s.auxiliary ℓ).point


abbrev lowFeatures (σ : Plan) (h : Left t n m) (h' : Left t n' m') :=
  integral (σ.target h h').point (interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D) (σ.jet t)

abbrev mainCell (h : Left t n m) (h' : Left t n' m') :=
  cellValue (input z) (output z) (lowFeatures σ h h') (mainMatrices z h h')

abbrev highFeatures (σ : Plan) (h : Left t n m) (h' : Left t n' m') :=
  integral (σ.target h h').point (interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D) (σ.jet t)

abbrev differenceCell (h : Left t n m) (h' : Left t n' m') :=
  cellValue (input z) (output z) (highFeatures σ h h') (mainMatrices z h h')

abbrev auxFeatures (ℓ : Sample t) :=
  integral (s.auxiliary ℓ).point (interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D) (σ.jet t)

abbrev auxCell (ℓ : Sample t) :=
  cellValue (input z) (output z) (auxFeatures s ℓ) (auxMatrices z s ℓ)

include s in
theorem main_modulo :
    Modulo (σ.guaranteedPower t)
      (masked (input z) (output z) (highFeatures σ h h') (mainMatrices z h h'))
      (masked (input z) (output z) (lowFeatures σ h h') (mainMatrices z h h')) :=
  low_congruence _ _ s.center

theorem aux_modulo (ℓ : Sample t) :
    Modulo ℓ.val
      (masked (input z) (output z) (auxFeatures s ℓ) (auxMatrices z s ℓ))
      (masked (input z) (output z) (highFeatures σ h h') (mainMatrices z h h')) :=
  high_congruence _ _ (s.helper ℓ) (z.congruent s ℓ)


include s

theorem main_ne : ∃ x, mainCell z h h' x x x x x x ≠ 0 := by
  have : Nonempty z.grid.pass.Index := Fintype.card_pos_iff.mp z.grid.index_pos
  exact cellValue_ne (low_ne _ _
    (z.grid.pass.targetLayers z.grid.common.route (Fin σ.blocks) (σ.target h h').point)
    z.denominator_pos (Nat.succ_pos _) (Nat.succ_pos _) s.shape s.center)

theorem difference_ne : ∃ x, differenceCell z h h' x x x x x x ≠ 0 := by
  have : Nonempty z.grid.pass.Index := Fintype.card_pos_iff.mp z.grid.index_pos
  exact cellValue_ne (high_ne _ _
    (z.grid.pass.targetLayers z.grid.common.route (Fin σ.blocks) (σ.target h h').point)
    z.denominator_pos (Nat.succ_pos _) (Nat.succ_pos _) s.shape s.center)

theorem aux_ne (ℓ : Sample t) : ∃ x, auxCell z s ℓ x x x x x x ≠ 0 := by
  have : Nonempty z.grid.pass.Index := Fintype.card_pos_iff.mp z.grid.index_pos
  exact cellValue_ne (helper_ne _ _
    (z.grid.pass.helperLayers z.grid.common.route (Fin σ.blocks) ℓ.val (σ.target h h').point (s.auxiliary ℓ).point)
    z.denominator_pos (Nat.succ_pos _) (Nat.succ_pos _) s.shape (s.helper ℓ))

theorem main_cast (a u l b r v) :
    (differenceCell z h h' a u l b r v : ZMod (σ.guaranteedPower t)) =
    (mainCell z h h' a u l b r v : ZMod (σ.guaranteedPower t)) :=
  (main_modulo z s).cell _ _ _ _ _ _

theorem aux_cast (ℓ : Sample t) (a u l b r v) :
    (auxCell z s ℓ a u l b r v : ZMod ℓ.val) =
    (differenceCell z h h' a u l b r v : ZMod ℓ.val) :=
  (aux_modulo z s ℓ).cell _ _ _ _ _ _

variable [Fintype (σ.Probes t m m')]

theorem main_small (a u l b r v) :
    |(mainCell z h h' a u l b r v : ℝ)| ≤
      Real.exp (Real.log (σ.lowLetter h h' z.mainBound)) :=
  Bounded.cell (low_bound (input z) (output z) (g := σ.target h h')
    (Z := mainMatrices z h h') (z.main_entry s)) _ _ _ _ _ _

theorem difference_small (a u l b r v) :
    |(differenceCell z h h' a u l b r v : ℝ)| ≤
      Real.exp (Real.log (σ.highLetter h h' z.mainBound)) :=
  Bounded.cell (high_bound (input z) (output z) (g := σ.target h h')
    (Z := mainMatrices z h h') (z.main_entry s)) _ _ _ _ _ _

theorem aux_small (ℓ : Sample t) (a u l b r v) :
    |(auxCell z s ℓ a u l b r v : ℝ)| ≤
      Real.exp (Real.log (s.helperLetter z.auxBound)) :=
  Bounded.cell ((high_bound (input z) (output z) (g := s.auxiliary ℓ)
    (Z := auxMatrices z s ℓ) (z.aux_entry s ℓ)).mono (s.helperLetter_le ℓ _)) _ _ _ _ _ _

end Singmaster.Rectangle

