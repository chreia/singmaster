module

public import Pascal.Decoder.Mask
public import Pascal.Decoder.Flexible
public import Pascal.Products.Rows

/-!
# Product-jet decoding on proportional binomial windows

The first and second row families can be the exact weighted cutoffs
or any finite supersets. The decoder works for every compatible helper
window and tolerates an arbitrary set of at most k bad channels.
-/

@[expose] public section

namespace Singmaster.Decoder

open Majority
open Contact.Elimination (contactBudget)
open Products (extra_le targetGrid helperGrid targetRow)

variable {p g n₁ n₂ m₁ m₂ r s q k t J c D L : ℕ} [Fact p.Prime]
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable (h : Left g n₁ m₁) (H : Left g n₂ m₂) (hr : r ≤ m₁) (hs : s ≤ m₂)

theorem targetLift_cast (K : Type) [Field K] [CharP K p] (b : Fin (r+1) × Fin (s+1)) (j : Fin 4) :
    ((targetGrid h H hr hs ℤ).point b j : Graph.W p K) =
      (targetLift h H hr hs K p).point b j :=
  centerLift_cast (targetRow h hr) (targetRow H hs) b j

theorem helperLift_cast (K : Type) [Field K] [CharP K p] (hq : 0 < q) (hcop : q.Coprime g)
    (b : Fin (r+1) × Fin (s+1)) (j : Fin 4) :
    ((helperGrid h H hr hs ℤ hq hcop).point b j : Graph.W p K) =
      (helperLift h H hr hs K p hq hcop).point b j :=
  centerLift_cast
    (fun i => (targetRow h hr i).lift (by have := h.1.1; omega) hq hcop)
    (fun i => (targetRow H hs i).lift (by have := H.1.1; omega) hq hcop) b j

section Ordinary

open MvPolynomial

variable {K : Type} [Field K] {r₁ r₂ : Products.Exp4 → Prop}

theorem lower_eq_firstPoly (r₁ r₂ : Products.Exp4 → Prop) :
    lower (K := K) r₁ r₂ = Products.firstPoly K r₁ r₂ := rfl

theorem upper_eq_secondPoly (m e : ℕ) (r₁ r₂ : Products.Exp4 → Prop) :
    upper (K := K) m e r₁ r₂ = Products.secondPoly K m e r₁ r₂ := rfl

theorem map_firstPoly (s : RowIndex r₁ r₂) :
    map (Int.castRingHom K) (Products.firstPoly ℤ r₁ r₂ s) = lower r₁ r₂ s := by
  cases s <;> simp [Products.firstPoly, Products.monomials, lower]

theorem map_secondPoly (m e : ℕ) (s : RowIndex r₁ r₂) :
    map (Int.castRingHom K) (Products.secondPoly ℤ m e r₁ r₂ s) = upper m e r₁ r₂ s := by
  cases s <;> simp [Products.secondPoly, Products.monomials, upper, Products.map_P]

theorem map_difference (m e : ℕ) (s : RowIndex r₁ r₂) :
    map (Int.castRingHom K)
        (Products.firstPoly ℤ r₁ r₂ s - Products.secondPoly ℤ m e r₁ r₂ s) =
      lower r₁ r₂ s - upper m e r₁ r₂ s := by
  rw [map_sub, map_firstPoly, map_secondPoly]

end Ordinary

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R] [FloorSemiring R] {δ : R}

/-- A simultaneous decoder for the exact ordinary row sets. -/
theorem exists_floor_window
    (hm : m₁ ≤ m₂) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hm₁ : 1000 ≤ m₁) (hlarge : 250000 * contactBudget ≤ m₂)
    (hp : Grid.transferThreshold contactBudget (m₁+⌊δ*m₁⌋₊) (m₂+⌊δ*m₂⌋₊) n₁ n₂ < p)
    (hfar : ¬ ∃ w, NearLine (2000 * contactBudget) m₂ n₁ n₂ w)
    (hD : 3 * contactBudget ≤ D + 135)
    (b : Budget (Fintype.card ι) k t J c (D + 382))
    (hc : blockCost D ≤ c) (hL : ordinaryScale D ≤ L) :
    let M₁ := m₁+⌊δ*m₁⌋₊
    let M₂ := m₂+⌊δ*m₂⌋₊
    let N := Fintype.card ι
    let r₁ := firstRows N t (D + 382) M₁ M₂ L
    let r₂ := secondRows N t c M₁ M₂ L
    let a := targetLift h H (extra_le hδ _) (extra_le hδ _) (ZMod p) p
    ∀ [Fintype (Subtype r₁)] [Fintype (Subtype r₂)],
    ∃ V : ((Fin (⌊δ*m₁⌋₊+1) × Fin (⌊δ*m₂⌋₊+1)) × Products.Jet J) →
        RowIndex r₁ r₂ → Pool ι (ZMod p),
      ∀ i, Decodes k J M₁ M₂ (exponent N k t J (D + 382)) (c * t * p) a i (V i) := by
  have hw : ⌊δ*m₁⌋₊ ≤ ⌊δ*m₂⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ₀)
  intro M₁ M₂ N r₁ r₂ a _ _
  exact exists_window h H (extra_le hδ _) (extra_le hδ _) (hm₁.trans (Nat.le_add_right _ _))
    (Nat.add_le_add hm hw) (hlarge.trans (Nat.le_add_right _ _)) hp hfar hD b hc hL
    (r₁ := r₁) (r₂ := r₂) (fun _ hi => hi) (fun _ hi => hi)

end Singmaster.Decoder
