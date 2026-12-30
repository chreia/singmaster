module

public import Wide.Growing.Push
public import Wide.Growing.Support

/-!
# One row for each ordinary Taylor coefficient

The selector depends on the chosen input label and order. Its coefficients
have Witt weight zero. The product with a normalized pair thus keeps
the total Witt bound and has the required joint order at every label.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Growing

open Products Majority FixedWide MvPolynomial
open Polarization.Witt (weight)

variable {σ : Plan} {t x M k a c p : ℕ} [Fact p.Prime]
    {G : FixedWide.Family x t M k a}

def Units (σ : Plan) (c p : ℕ) [Fact p.Prime] (G : FixedWide.Family x t M k a) : Prop :=
  ∀ b, ∃ A B H : Mixed a (ZMod p),
    Normalized p M k σ.e (time σ t) (joint σ t) c σ.D (G.input b) A B H

abbrev RowSpace (σ : Plan) (t x M k a p : ℕ) :=
  Family.Entry x (σ.jet t) →
    Probe M (k*a) σ.e σ.blocks (σ.power t) σ.C σ.D → DigitPoly a (ZMod p)

variable [Fintype (Subtype (Products.firstRows M (k*a) σ.e σ.blocks (σ.power t) σ.D))]
variable [Fintype (Subtype (Products.secondRows M (k*a) σ.e σ.blocks (σ.power t) σ.C))]

theorem Units.rows (h : Units σ c p G)
    (hr : σ.Ready t) (hc : 1000*(c+σ.D+1) ≤ σ.C)
    (hx : Function.Injective (G.ordinary (ZMod p)).x)
    (hM : x ≤ M) (hN : 0 < k*a) :
    ∃ W : RowSpace σ t x M k a p,
      (∀ i s, Weighted (weight p) (bracket σ t c*p) (W i s)) ∧
      TargetOrder p (joint σ t*p) (G.ordinary (ZMod p)) G.input W ∧
      ∀ {u : ℕ} (F : FixedWide.Family x u M k a),
        HelperOrder p (joint σ t*p) M (divisor σ t) (F.ordinary (ZMod p)) F.input W := by
  let g := G.ordinary (ZMod p)
  have hy : Function.Injective g.y := Function.injective_of_subsingleton _
  have hfit : Fits (weights4 M (k*a) σ.e) (scale4 M (k*a) σ.e)
      (Fintype.card (Fin x)) (Fintype.card (Fin 1)) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact weights4_fits hM hN σ.weight
  have hs (i : Family.Entry x (σ.jet t)) :
      ∃ P : MvPolynomial (Fin 4) (ZMod p),
        Weighted (weights4 M (k*a) σ.e) (3*(σ.jet t+1)*scale4 M (k*a) σ.e) P ∧
        G.Selects P i := by
    have : Nonempty (Fin x) := ⟨i.1.1⟩
    obtain ⟨P,hP,he⟩ := g.exists_selector hx hy i.1 i.2.1 i.2.2
    exact ⟨P,weighted_of_support hP hfit,he⟩
  choose P hP sel using hs
  choose A B H hz using h
  let low := fun i : Family.Entry x (σ.jet t) => map C (P i) * A i.1
  let high := fun i : Family.Entry x (σ.jet t) => padded σ t M (P i) (H i.1)
  let W : RowSpace σ t x M k a p := fun i => pack _ _ (low i) (high i)
  have hl (i : Family.Entry x (σ.jet t)) :=
    first_support hr hc (hP i) (hz i.1).ordA
  have hh (i : Family.Entry x (σ.jet t)) :=
    second_support hr hc (hP i) (hz i.1).ordH
  refine ⟨W,?_,?_,?_⟩
  · exact fun i s => pack_weighted
      (constant_coefficients p (P i) (hz i.1).witA) (padded_witt σ t M p (P i) (hz i.1).witH) s
  · intro i j
    unfold W low
    rw [read_S₁ (hl i), ← G.ordinaryCenter_eq]
    exact (sel i).target (jet_le_joint σ t) (hz i.1).unit j
  · intro u F i j
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    unfold W low high
    rw [read_S₁ (hl i), read_S₂ (hh i), recover hr, ← (hz i.1).div, ← F.ordinaryCenter_eq]
    exact (((hz i.1).agree F j.1).mul_left (map C (P i))).at_coeff (jet_le_joint σ t) j.2

end Singmaster.Growing
