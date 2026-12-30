module

public import Wide.FixedWide.Contact
public import Wide.FixedWide.Separation
public import Pascal.Pair.Main

/-!
# Invariant derivatives along the first coordinate
-/

@[expose] public section

namespace Singmaster.FixedWide

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph
  Singmaster.Pair Slot MvPolynomial

variable {p m k A D : ℕ} [Fact p.Prime]

noncomputable def grid (p m k A : ℕ) [Fact p.Prime] :
    Marks (m+A*k) k → Point (ZMod p) := fun i =>
  rows ((i.1.val : W p (ZMod p)) - ((A*k : ℕ) : W p (ZMod p))) (i.2.val : W p (ZMod p))

theorem grid_eq (s : Slide A k) {i j : ℕ} (hi : i < m) (hj : j < k) :
    ∃ t, grid p m k A t = Contact.add p (backward p (offset s)) (mark p i j) := by
  refine ⟨⟨⟨i+A*k-s.val,by omega⟩, ⟨j,hj⟩⟩, ?_⟩
  have he : ((i+A*k-s.val : ℕ) : W p (ZMod p)) - ((A*k : ℕ) : W p (ZMod p)) =
      -(s.val : W p (ZMod p)) + (i : W p (ZMod p)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    ring
  simp only [grid, backward, mark, offset, ← rows_add, he, Nat.cast_zero, neg_zero, zero_add]

def Moved (p m k A : ℕ) [Fact p.Prime] (f : Poly (ZMod p)) : Prop :=
  ∀ s : Slide A k, ∀ r : Exponent, cost (slotWeight p) r ≤ 8*p →
    Bounds p m k (translate p (backward p (offset s)) (invariantCoeff p r f)) ∧
    Replacement p m k (translate p (backward p (offset s)) (invariantCoeff p r f))

theorem exists_moved (hk : 2 ≤ k) (hm : 375*(A*k)+3200 ≤ m)
    (hmp : m ≤ p) (hkp : k ≤ p) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Bounds p m k f ∧ Moved p m k A f := by
  let a : Fin (m+A*k) → ZMod p := fun j =>
    ((j.val : W p (ZMod p)) - ((A*k : ℕ) : W p (ZMod p))).lo
  obtain ⟨f,hf,hb,hc⟩ := exists_contact hk (show m ≤ m+A*k by omega)
    (by omega) a (grid p m k A) (fun _ => rfl)
  refine ⟨f,hf,hb,?_⟩
  intro s r hr
  refine ⟨(hb.invariant r).translated _,
    derivative_replacement (by omega) (by omega) hmp hkp hb _ hr ?_⟩
  intro i hi j hj
  obtain ⟨t,ht⟩ := grid_eq (p := p) s hi hj
  rw [← ht]
  exact hc t

end Singmaster.FixedWide
