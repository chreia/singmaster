module

public import Pascal.Elimination.Reduction
public import Pascal.Elimination.Shift
public import Pascal.Graph.Shifts

/-!
# A degree bound for the shifted eliminant and its graph representatives
-/

@[expose] public section

namespace Singmaster.Contact.Elimination

/-- The product of 76 copies of an eliminant of joint row weight at most 9p. -/
def contactBudget : ℕ := 684

theorem contactBudget_pos : 0 < contactBudget := by decide

end Singmaster.Contact.Elimination

noncomputable section
namespace Singmaster.Contact.Plain

open Singmaster.Grid Singmaster.Graph Slot Elimination

variable {p m n : ℕ} [Fact p.Prime]

def shiftedMarks (p m n : ℕ) [Fact p.Prime] :
    Marks (m + m/500) (n + n/500) → Point (ZMod p) :=
  fun i => rows ((i.1.val : W p (ZMod p)) - ((m/500 : ℕ) : W p (ZMod p)))
    ((i.2.val : W p (ZMod p)) - ((n/500 : ℕ) : W p (ZMod p)))

private theorem shiftedMark_eq {s : ℕ × ℕ} (hs : s ∈ shiftBox m n) {j k : ℕ}
    (hj : j < m) (hk : k < n) :
    ∃ i, shiftedMarks p m n i = Contact.add p (backward p s) (mark p j k) := by
  obtain ⟨h₁, h₂⟩ := mem_shiftBox.mp hs
  refine ⟨⟨⟨j+m/500-s.1, by omega⟩, ⟨k+n/500-s.2, by omega⟩⟩, ?_⟩
  have eq (a b c : ℕ) (h : c ≤ b) :
      ((a+b-c : ℕ) : W p (ZMod p)) - (b : W p (ZMod p)) =
        -(c : W p (ZMod p)) + (a : W p (ZMod p)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    ring
  simp only [shiftedMarks, backward, mark, ← rows_add, eq j _ _ h₁, eq k _ _ h₂]

def MarksAt (p m n : ℕ) [Fact p.Prime] (a : Point (ZMod p)) :=
  ∃ i, shiftedMarks p m n i = a

/-- A nonzero bivariate polynomial together with a decomposition of its Frobenius lift. -/
structure Witness (p m n A : ℕ) [Fact p.Prime] where
  B : Plane (ZMod p)
  ne_zero : B ≠ 0
  degree_left : B.degreeOf 0 ≤ A*m
  degree_right : B.degreeOf 1 ≤ A*n
  span : Span p m n 76 228 456 (239*p) (MarksAt p m n) (baseLift p B)

/-- Choose one eliminant for every backward shift in the rectangle. -/
theorem ready (hm : 1000 ≤ m) (hn : 1000 ≤ n) (hp : 10000 ≤ p) :
    Nonempty (Witness p m n contactBudget) := by
  obtain ⟨f, hf, hctrl, ht, hc⟩ := contact (p := p) (by omega) hm hn
    (by omega) (by omega) (by omega) (by omega) (shiftedMarks p m n)
  have he : Local p m n 1 3 (L p) (MarksAt p m n) f := by
    refine ⟨⟨ht, hctrl.rows⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hc i
  obtain ⟨g, hg, hsize, hs, hzero⟩ := Plain.reduce hp hf he
  have hbase := baseLift_ordinary hsize hzero
  obtain ⟨hleft, hright⟩ := ordinary_degrees (Fact.out : p.Prime).pos
    (by omega : 0<m) (by omega : 0<n) hsize
  have hne : ordinary p g ≠ 0 := by
    intro heq
    rw [heq, map_zero] at hbase
    exact hg hbase.symm
  exact ⟨⟨_, hne, hleft, hright, by rw [hbase]; exact hs⟩⟩

/-- All generators have a common replacement bound at each prescribed translation. -/
theorem atom {s : ℕ × ℕ} (hm : 0<m) (hn : 0<n) (hmp : m ≤ p) (hnp : n ≤ p)
    (hs : s ∈ shiftBox m n) {f : Poly (ZMod p)}
    (h : Local p m n 76 228 (239*p) (MarksAt p m n) f) :
    Bounds p m n (translate p (backward p s) f) ∧
      Replacement p m n (translate p (backward p s) f) := by
  have hc := h.degree.ctrl
  have hf : Bounds p m n f := bounds_caps.mpr
    ⟨hc.first.mono (by decide), hc.second.mono (by decide), hc.rows⟩
  have hb := hf.translated (backward p s)
  refine ⟨hb, exists_replacement hm hn hmp hnp hb ?_⟩
  intro j hj k hk
  rw [translate_translate]
  exact Direct.Deep.to_direction (h.local_order _ (shiftedMark_eq hs hj hk)) (by omega)

end Singmaster.Contact.Plain
end
