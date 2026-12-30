module

public import Pascal.Decoder.Existence

/-!
# Witt lifts of integral centers

The four ordinary coordinates and four pairs of Witt coordinates are
obtained by reducing the same integral centers. Thus the quotient
coordinates match automatically.
-/

@[expose] public section

namespace Singmaster.Decoder

open Graph Pair Majority
open Products (Center targetRow targetGrid helperGrid)

variable {K A B : Type} [Field K]
variable {p g m n : ℕ} [Fact p.Prime] [CharP K p]

/-- The canonical lift of a grid of integral centers. -/
noncomputable def centerLift (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (c : A → Center g m) (d : B → Center g n) :
    Lift p m n (Center.grid K c d) where
  point := (Center.grid (W p K) c d).point
  graph i := Center.grid_graph (W p K) c d i
  aligned i := by
    intro j
    have h (r : ℕ) : (r : W p K).lo ^ p = (r : K) := by
      rw [W.nat_lo]
      exact map_natCast (frobenius K p) r
    fin_cases j <;> exact h _

theorem wEval_center (c : A → Center g m) (d : B → Center g n) (i : A × B) :
    wEval ((centerLift K p c d).point i) =
      centerMap p (RingHom.id K) (c i.1) (d i.2) 0 := by
  have hz (s : Contact.Slot) : W.teich p ((0 : Contact.Point K) s) = 0 := rfl
  simp only [centerMap, hz, add_zero]
  rfl

variable {n₁ n₂ m₁ m₂ r s q : ℕ}
variable (h : Left g n₁ m₁) (H : Left g n₂ m₂) (hr : r ≤ m₁) (hs : s ≤ m₂)

noncomputable def targetLift (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Lift p (m₁+r) (m₂+s) (targetGrid h H hr hs K) :=
  centerLift K p (targetRow h hr) (targetRow H hs)

noncomputable def helperLift (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hq : 0 < q) (hcop : q.Coprime g) :
    Lift p (m₁+r) (m₂+s) (helperGrid h H hr hs K hq hcop) :=
  centerLift K p
    (fun i => (targetRow h hr i).lift (by have := h.1.1; omega) hq hcop)
    (fun j => (targetRow H hs j).lift (by have := H.1.1; omega) hq hcop)

omit [Fact p.Prime] in
theorem target_separated (hp : r < p) :
    Function.Injective fun i => ((targetRow h hr i).x : K) := by
  intro i j he
  simp only [Products.targetRow_x, Nat.cast_add, add_right_inj] at he
  exact Fin.ext (Grid.small_cast_injective (by omega) (by omega) hp he)

end Singmaster.Decoder
