module

public import Pascal.MixedPair.Bridge

/-!
# Selecting representatives from the shifted polynomial
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph Slot MvPolynomial

variable {τ : Type*} {p M A B c D : ℕ} [Fact p.Prime]

def Available (p M A B c : ℕ) [Fact p.Prime] : Prop :=
  ∃ f : Poly (ZMod p), f ≠ 0 ∧ Bounds p M M f ∧ Shifts p M A B c f

/-- A simultaneous pair for an arbitrary finite set of labels. -/
theorem of_available {T : Finset τ} {u : τ → Increment → ZMod p}
    (hM : A+B=M) (hc : c+A ≤ 2*M) (hm : 0 < M)
    (hp : 3200*3200 ≤ p) (hD : 6*contactBudget+6 ≤ D)
    (hf : Available p M A B c)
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
  obtain ⟨f,hf,hb,hr⟩ := hf
  obtain ⟨g⟩ := eliminate hp hm hm hf hb
  obtain ⟨v⟩ := ht g.ne_zero g.degree_left g.degree_right
  exact of_transfer g v hm hM hc hD hr hT hu hq

end Singmaster.MixedPair
