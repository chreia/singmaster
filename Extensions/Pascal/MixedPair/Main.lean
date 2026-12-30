module

public import Pascal.MixedPair.Window
public import Pascal.Collapse.Main

/-!
# Bounded representatives for every sufficiently large displacement

The square identity and triangular expansion preserve the row bound D+376
and the marked power D+382. At every target the first quotient is a unit
in the residue field, so the low representative can be chosen nonzero
simultaneously on the whole grid.
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph Slot MvPolynomial
open Singmaster.Displacement (target ordinary)
open Singmaster.Decoder (wEval)

variable {τ : Type*} {p M A B c D : ℕ} [Fact p.Prime]

theorem available (hM : A+B=M) (hm : 10000 ≤ M) (hp : M+3*(M/200/50) < p) :
    Available p M A B c :=
  Collapse.exists_shifted_replacement (c := c) (L := M/200) hM hm (by omega) hp

/-- The target set may be arbitrary when the rectangular transfer is supplied. -/
theorem exists_pair {T : Finset τ} {u : τ → Increment → ZMod p}
    (hM : A+B=M) (hc : c+A ≤ 2*M) (hm : 10000 ≤ M)
    (hp : M + 3*(M/200/50) < p) (hp' : 3200*3200 ≤ p) (hD : 6*contactBudget+6 ≤ D)
    (ht : ∀ {f : Plane (ZMod p)}, f ≠ 0 → f.degreeOf 0 ≤ contactBudget*M →
      f.degreeOf 1 ≤ contactBudget*M →
      Nonempty (MixedGrid.Transfer contactBudget M D T
        (fun t => (u t (.inl x), u t (.inl y))) f))
    (hT : T.card < Fintype.card (ZMod p))
    (hu : ∀ t ∈ T, u t (.inr x) ≠ 0)
    (hq : Affine.good T (fun t => (u t (.inl x), u t (.inl y)))
      (Affine.axis (ZMod p) 0 M 1)) :
    ∃ a b : Jet (ZMod p), Paired p M A B c D (totalBudget contactBudget D) a b ∧
      ∀ t ∈ T, eval (u t) a ≠ 0 := by
  exact of_available hM hc (by omega) hp' hD (available hM hm hp) ht hT hu hq

variable {a b x y e : ℕ}

/-- The single pair for the actual target rectangle. -/
theorem exists_window (ha : 0 < a) (hb : 0 < b) (h : Directions.Shift a b x y)
    (he : e ≤ a+b) (hlarge : 200000000*contactBudget ≤ a+b)
    (hx : (a+b)^(MixedGrid.exponent contactBudget) < x)
    (hp : MixedGrid.threshold contactBudget (a+b+3*e) x y < p)
    (hD : 6*contactBudget+6 ≤ D) :
    ∃ F G : Jet (ZMod p),
      Paired p (a+b+3*e) (a+e) (b+2*e) (b+e) D (totalBudget contactBudget D) F G ∧
      ∀ i, wEval (fun j => (((ordinary ℤ (target a b x y e)).point i j) :
          Graph.W p (ZMod p))) F ≠ 0 := by
  have hB := contactBudget_pos
  have hm : 10000 ≤ a+b+3*e := by omega
  exact window_of_available ha hb h he hlarge hx hp hD
    (available (by omega) hm (size_of_threshold hm hp).1)

end Singmaster.MixedPair
