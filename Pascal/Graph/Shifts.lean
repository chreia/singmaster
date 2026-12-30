module

public import Pascal.Graph.Main
public import Pascal.Grid.LineCount

/-!
# Backward shifts of Witt inputs
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Singmaster.Grid Slot

variable {p : ℕ} [Fact p.Prime]

def backward (p : ℕ) [Fact p.Prime] (s : ℕ × ℕ) : Point (ZMod p) :=
  rows (-(s.1 : W p (ZMod p))) (-(s.2 : W p (ZMod p)))

@[simp] theorem backward_x (s : ℕ × ℕ) : backward p s x = -(s.1 : ZMod p) := by
  simp [backward, rows, point]

@[simp] theorem backward_y (s : ℕ × ℕ) : backward p s y = -(s.2 : ZMod p) := by
  simp [backward, rows, point]

end Singmaster.Graph
