module

public import Pascal.Graph.Main
public import Pascal.Grid.LineCount

/-!
# A common auxiliary polynomial for the full box of backward shifts

The enlarged mark interval is [−⌊m/50⌋,m). All shifts of the original
root grid therefore use one and the same auxiliary polynomial.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Singmaster.Grid Slot

variable {p m n : ℕ} [Fact p.Prime]

def backward (p : ℕ) [Fact p.Prime] (s : ℕ × ℕ) : Point (ZMod p) :=
  rows (-(s.1 : W p (ZMod p))) (-(s.2 : W p (ZMod p)))

@[simp] theorem backward_x (s : ℕ × ℕ) : backward p s x = -(s.1 : ZMod p) := by
  simp [backward, rows, point]

@[simp] theorem backward_y (s : ℕ × ℕ) : backward p s y = -(s.2 : ZMod p) := by
  simp [backward, rows, point]

private def shiftedMarks (p m n : ℕ) [Fact p.Prime] :
    Marks (m + m/50) (n + n/50) → Point (ZMod p) :=
  fun i => rows ((i.1.val : W p (ZMod p)) - ((m/50 : ℕ) : W p (ZMod p)))
    ((i.2.val : W p (ZMod p)) - ((n/50 : ℕ) : W p (ZMod p)))

private theorem shiftedMark_eq {s : ℕ × ℕ} (hs : s ∈ shiftBox m n) {j k : ℕ}
    (hj : j < m) (hk : k < n) :
    ∃ i, shiftedMarks p m n i = Contact.add p (backward p s) (mark p j k) := by
  obtain ⟨h₁,h₂⟩ := mem_shiftBox.mp hs
  refine ⟨⟨⟨j+m/50-s.1, by omega⟩, ⟨k+n/50-s.2, by omega⟩⟩, ?_⟩
  have eq (a b c : ℕ) (h : c ≤ b) :
      ((a+b-c : ℕ) : W p (ZMod p)) - (b : W p (ZMod p)) =
        -(c : W p (ZMod p)) + (a : W p (ZMod p)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    ring
  simp only [shiftedMarks, backward, mark, ← rows_add, eq j _ _ h₁, eq k _ _ h₂]

/-- Simultaneous contact before the derivative and graph replacements. -/
theorem exists_shifted_contact (p : ℕ) [Fact p.Prime] (hm : 1000 ≤ m) (hn : 1000 ≤ n) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Bounds p m n f ∧
      ∀ s ∈ shiftBox m n, ∀ j < m, ∀ k < n,
        ContactAt p (Contact.add p (backward p s) (mark p j k)) f := by
  obtain ⟨f,hf,hb,hc⟩ := exists_contact hm hn (by omega) (by omega) (by omega) (by omega)
    (shiftedMarks p m n)
  refine ⟨f,hf,hb,?_⟩
  intro s hs j hj k hk
  obtain ⟨i,hi⟩ := shiftedMark_eq (p := p) hs hj hk
  rw [← hi]
  exact hc i

/-- All invariant derivatives of all backward shifts have bounded replacements. -/
theorem exists_shifted_replacement (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    (hmp : m ≤ p) (hnp : n ≤ p) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Bounds p m n f ∧
      ∀ s ∈ shiftBox m n, ∀ r : Exponent, cost (slotWeight p) r ≤ 8*p →
        Bounds p m n (translate p (backward p s) (invariantCoeff p r f)) ∧
        Replacement p m n (translate p (backward p s) (invariantCoeff p r f)) := by
  obtain ⟨f,hf,hb,hc⟩ := exists_shifted_contact p hm hn
  refine ⟨f,hf,hb,?_⟩
  intro s hs r hr
  exact ⟨(hb.invariant r).translated _,
    derivative_replacement (by omega) (by omega) hmp hnp hb _ hr (hc s hs)⟩

end Singmaster.Graph

