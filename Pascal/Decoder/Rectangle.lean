module

public import Pascal.Decoder.Operation
public import Pascal.Decoder.Main

/-!
# Actual rectangle identities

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
variable {p J d A N k m n e : ℕ} [Fact p.Prime] [CharP K p]
variable {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
variable {g : Products.Grid X Y K} {a : Lift p m n g}
variable {V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Pool ι K}

variable {Λ I O R S L E : Type}

def triple (K : Type) [Field K] (F : L → Poly ℤ) (b c d : L) : Poly K :=
  castRow K F b * castRow K F c * castRow K F d

theorem actual_column (K : Type) [Field K] (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ)
    (T : E → Poly ℤ) (l : Λ) (j : Products.Jet J) (b c d : L) :
    actual K z F T J l j b c d =
      column (castPoint K z l) (fun s => triple K F b c d * castRow K T s) j.val := by
  rw [Rectangle.actual_features]
  funext s
  simp only [Cuts.features, column, triple, mul_assoc]

theorem ideal_column (K : Type) [Field K] [DecidableEq Λ] (z : Λ → Fin 4 → ℤ)
    (F : L → Poly ℤ) (l : Λ) (j : Products.Jet J) (b c d : L) :
    ideal K z F J l j b c d =
      fun q => ∑ t ∈ Finset.antidiagonal j.val,
        (Cuts.shift (castPoint K z l) (triple K F b c d)).coeff t.1 *
          if l = q.1 ∧ t.2 = q.2.val then 1 else 0 := by
  rw [Rectangle.ideal_convolution, Rectangle.raw_cast]
  funext q
  exact Rectangle.ideal_formula _ _ _ _ _ _ _ _ _ _

variable (h : ∀ i, Decodes k J m n e d a i (V i))
variable (hd : A + d ≤ N) (hA : 4 * A ≤ J * p)
variable (F : L → Poly ℤ)
variable (input : I → R) (output : O → S) (source : R → Mask) (base : S → Mask)

include h hd hA

theorem rectangle_target
    (z : X × Y → Fin 4 → ℤ)
    (Z : X × Y → Channel ι → Matrix O I ℤ) (c : X × Y → Channel ι → K)
    (hlo : castPoint K z = g.point)
    (hhi : ∀ l j, (z l j : Graph.W p K) = a.point l j) :
    (operator A N V).Target (base ∘ output) (packetBank p N A K input output source (shifted ι z base) Z c) k
      (actual K z F (Products.firstPoly ℤ r₁ r₂) J) (ideal K z F J) := by
  have hN := (Nat.le_add_right _ _).trans hd
  apply target_of_columns
  intro x i y l u b b' b''
  rw [actual_column, ideal_column, hlo]
  have hl : castRow K (Products.firstPoly ℤ r₁ r₂) = lower r₁ r₂ := funext map_firstPoly
  rw [hl]
  refine tag_target (packetBank p N A K input output source (shifted ι z base) Z c) h hd hA
    (packetBank_F p N A K input output source (shifted ι z base) Z c hN) l x i y
    (packetBank_G p N A K input output source (shifted ι z base) Z c hN l)
    (reduceMask p K ∘ (base ∘ output) ∘ y) l u (triple K F b b' b'') ?_
  intro j
  have hr := packetBank_range p N A K input output source (shifted ι z base) Z c l j (output (y j))
  simp only [shifted, map_mul, Packet.reduce_central, hhi] at hr
  exact hr

theorem rectangle_helper {X' Y' : Type} {G : Products.Grid X' Y' K} (a' : Lift p m n G)
    (z : X' × Y' → Fin 4 → ℤ)
    (Z : X' × Y' → Channel ι → Matrix O I ℤ) (c : X' × Y' → Channel ι → K)
    (hlo : castPoint K z = G.point)
    (hhi : ∀ l j, (z l j : Graph.W p K) = a'.point l j) :
    (operator A N V).Helper (base ∘ output) (packetBank p N A K input output source (shifted ι z base) Z c) k
      (actual K z F (Products.firstPoly ℤ r₁ r₂ - Products.secondPoly ℤ m e r₁ r₂) J) := by
  have hN := (Nat.le_add_right _ _).trans hd
  apply helper_of_columns
  intro x i y l u b b' b''
  rw [actual_column, hlo]
  have hl : castRow K (Products.firstPoly ℤ r₁ r₂ - Products.secondPoly ℤ m e r₁ r₂) =
      lower r₁ r₂ - upper m e r₁ r₂ := funext (map_difference m e)
  rw [hl]
  refine tag_helper (packetBank p N A K input output source (shifted ι z base) Z c) h hd hA
    (packetBank_F p N A K input output source (shifted ι z base) Z c hN) l x i y
    (packetBank_G p N A K input output source (shifted ι z base) Z c hN l)
    (reduceMask p K ∘ (base ∘ output) ∘ y) a' l u (triple K F b b' b'') ?_
  intro j
  have hr := packetBank_range p N A K input output source (shifted ι z base) Z c l j (output (y j))
  simp only [shifted, map_mul, Packet.reduce_central, hhi] at hr
  exact hr

end Singmaster.Decoder
