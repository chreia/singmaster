module

public import Pascal.Decoder.Rectangle
public import Wide.Growing.Columns.TagBank

/-!
# Rectangle identities with independent channel centers

The two ordinary polynomial families have integral coefficients. Their
product coefficients reduce to the field where the decoder acts. A
target yields the ideal tag basis and each helper gives zero, up to
the image of the corresponding high-discrepancy rectangle.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Decoder

open Rectangle (actual ideal castPoint castRow Poly)
open Packet (packetBank packetBank_F packetBank_G packetBank_range reduceMask)
open Transport (Mask)
open Cuts (attach column)

variable {K ι X Y : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable [DecidableEq X] [DecidableEq Y]
variable {p J d A N k m e H : ℕ} [Fact p.Prime] [CharP K p]
variable {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
variable {g : Products.Grid X Y K} {α : X × Y → Channel ι → ℤ}
variable {X' Y' : Type} {G : Products.Grid X' Y' K} {α' : X' × Y' → Channel ι → ℤ}
variable {V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Packet.Channels (Channel ι) K}

variable {Λ I O R S L E : Type}

/-- The mask translation is specified separately for each channel. -/
def shiftedWide (ι : Type) (α : Λ → Channel ι → ℤ) (base : S → Mask) :
    Λ → Channel ι → S → Mask :=
  fun l j b => Mask.central (α l j) * base b

/-- One packet operator for the target and every helper family. -/
def operatorWide {U : Type} [Fintype E] (A N : ℕ) (V : U → E → Packet.Channels (Channel ι) K) :
    Operator ι K E U p A N :=
  fun ν => directWide A N V (reduceMask p K ∘ ν)

variable (h : TargetWide p d H g α V) (h' : HelperWide p d H m e G α' V)
variable (hd : A + d ≤ N) (hA : Fintype.card (Channel ι) * A + k*d ≤ H)
variable (F : L → Poly ℤ)
variable (input : I → R) (output : O → S) (source : R → Mask) (base : S → Mask)

include hd hA

include h in
theorem rectangle_targetWide
    (z : X × Y → Fin 4 → ℤ)
    (Z : X × Y → Channel ι → Matrix O I ℤ) (c : X × Y → Channel ι → K)
    (hlo : castPoint K z = g.point) :
    (operatorWide A N V).Target (base ∘ output) (packetBank p N A K input output source (shiftedWide ι α base) Z c) k
      (actual K z F (Products.firstPoly ℤ r₁ r₂) J) (ideal K z F J) := by
  have hN := (Nat.le_add_right _ _).trans hd
  apply target_of_columns
  intro x i y l u b b' b''
  rw [actual_column, ideal_column, hlo]
  have hl : castRow K (Products.firstPoly ℤ r₁ r₂) = lower r₁ r₂ := funext map_firstPoly
  rw [hl]
  refine tag_targetWide (packetBank p N A K input output source (shiftedWide ι α base) Z c) h hd hA
    (packetBank_F p N A K input output source (shiftedWide ι α base) Z c hN) l x i y
    (packetBank_G p N A K input output source (shiftedWide ι α base) Z c hN l)
    (reduceMask p K ∘ (base ∘ output) ∘ y) l u (triple K F b b' b'') ?_
  intro j
  have hr := packetBank_range p N A K input output source (shiftedWide ι α base) Z c l j (output (y j))
  simp only [shiftedWide, map_mul, Packet.reduce_central] at hr
  exact hr

include h' in
omit [DecidableEq X] [DecidableEq Y] in
theorem rectangle_helperWide
    (z : X' × Y' → Fin 4 → ℤ)
    (Z : X' × Y' → Channel ι → Matrix O I ℤ) (c : X' × Y' → Channel ι → K)
    (hlo : castPoint K z = G.point) :
    (operatorWide A N V).Helper (base ∘ output) (packetBank p N A K input output source (shiftedWide ι α' base) Z c) k
      (actual K z F (Products.firstPoly ℤ r₁ r₂ - Products.secondPoly ℤ m e r₁ r₂) J) := by
  have hN := (Nat.le_add_right _ _).trans hd
  apply helper_of_columns
  intro x i y l u b b' b''
  rw [actual_column, hlo]
  have hl : castRow K (Products.firstPoly ℤ r₁ r₂ - Products.secondPoly ℤ m e r₁ r₂) =
      lower r₁ r₂ - upper m e r₁ r₂ := funext (map_difference m e)
  rw [hl]
  refine tag_helperWide (packetBank p N A K input output source (shiftedWide ι α' base) Z c) h' hd hA
    (packetBank_F p N A K input output source (shiftedWide ι α' base) Z c hN) l x i y
    (packetBank_G p N A K input output source (shiftedWide ι α' base) Z c hN l)
    (reduceMask p K ∘ (base ∘ output) ∘ y) l u (triple K F b b' b'') ?_
  intro j
  have hr := packetBank_range p N A K input output source (shiftedWide ι α' base) Z c l j (output (y j))
  simp only [shiftedWide, map_mul, Packet.reduce_central] at hr
  exact hr

end Singmaster.Decoder

