module

public import Wide.Growing.Push
public import Wide.Growing.Support
public import Pascal.MixedDecoder.Selectors

/-!
# Rows of the mixed decoder
-/

@[expose] public section

noncomputable section
namespace Singmaster.MixedDecoder

open Products Majority FixedWide MvPolynomial Growing
open Polarization.Witt (weight)
open Displacement (Rows ordinary)

variable {σ : Plan} {t e M a b c C₀ p : ℕ} [Fact p.Prime] {G : Rows e}

def Units (σ : Plan) (t M a b c C₀ p : ℕ) [Fact p.Prime] (G : Rows e) : Prop :=
  ∀ i, ∃ A H : Mixed 0 (ZMod p),
    Normal p M a b c σ.e (time σ t) (joint σ t) C₀ σ.D ((ordinary ℤ G).point i) A H

abbrev Space (σ : Plan) (t e M p : ℕ) :=
  Entry e (σ.jet t) →
    Probe M M σ.e σ.blocks (σ.power t) σ.C σ.D → DigitPoly 0 (ZMod p)

variable [Fintype (Subtype (Products.firstRows M M σ.e σ.blocks (σ.power t) σ.D))]
variable [Fintype (Subtype (Products.secondRows M M σ.e σ.blocks (σ.power t) σ.C))]

theorem Units.rows (h : Units σ t M a b c C₀ p G)
    (hr : σ.Ready t) (hc : 1000*(C₀+σ.D+1) ≤ σ.C)
    (hx : Function.Injective (ordinary (ZMod p) G).x)
    (hy : Function.Injective (ordinary (ZMod p) G).y) (hM : e+1 ≤ M) :
    ∃ W : Space σ t e M p,
      (∀ i s, Weighted (weight p) (bracket σ t C₀*p) (W i s)) ∧
      TargetOrder p (joint σ t*p) (ordinary (ZMod p) G) (inputs G) W ∧
      ∀ (F : Rows e), (∀ i, Center M a b c ((ordinary ℤ F).point i)) →
        HelperOrder p (joint σ t*p) M (divisor σ t) (ordinary (ZMod p) F) (inputs F) W := by
  let g := ordinary (ZMod p) G
  have hfit : Fits (weights4 M M σ.e) (scale4 M M σ.e)
      (Fintype.card (Fin (e+1))) (Fintype.card (Fin (e+1))) := by
    rw [Fintype.card_fin]
    exact weights4_fits hM hM σ.weight
  have hs (i : Entry e (σ.jet t)) :
      ∃ P : MvPolynomial (Fin 4) (ZMod p),
        Weighted (weights4 M M σ.e) (3*(σ.jet t+1)*scale4 M M σ.e) P ∧
        Selects G P i := by
    have : Nonempty (Fin (e+1)) := ⟨i.1.1⟩
    obtain ⟨P,hP,he⟩ := g.exists_selector hx hy i.1 i.2.1 i.2.2
    exact ⟨P,weighted_of_support hP hfit,he⟩
  choose P hP sel using hs
  choose A H hz using h
  let low := fun i : Entry e (σ.jet t) => map C (P i) * A i.1
  let high := fun i : Entry e (σ.jet t) => padded σ t M (P i) (H i.1)
  let W : Space σ t e M p := fun i => pack _ _ (low i) (high i)
  have hl (i : Entry e (σ.jet t)) :=
    first_support hr hc (hP i) (hz i.1).ordA
  have hh (i : Entry e (σ.jet t)) :=
    second_support hr hc (hP i) (hz i.1).ordH
  refine ⟨W,?_,?_,?_⟩
  · exact fun i s => pack_weighted
      (constant_coefficients p (P i) (hz i.1).witA) (padded_witt σ t M p (P i) (hz i.1).witH) s
  · intro i j
    unfold W low
    rw [read_S₁ (hl i), ← ordinaryCenter_eq G]
    exact (sel i).target (jet_le_joint σ t) (hz i.1).unit j
  · intro F hF i j
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    unfold W low high
    rw [read_S₁ (hl i), read_S₂ (hh i), recover hr, ← ordinaryCenter_eq F]
    exact (((hz i.1).agree (hF j.1)).mul_left (map C (P i))).at_coeff (jet_le_joint σ t) j.2

end Singmaster.MixedDecoder
