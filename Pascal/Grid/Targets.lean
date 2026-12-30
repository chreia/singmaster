module

public import Pascal.Grid.Shifts
public import Pascal.Products.Targets

/-!
# Translated polynomials on binomial target windows
-/

@[expose] public section

noncomputable section

namespace Singmaster.Grid

open Singmaster.Affine (Poly axis good separated)
open Singmaster.Products (targetRow floorTarget extra_le)

variable {K : Type*} [Field K] {t k m a b n N B p : ℕ}

/-- Reduction of a pair of integral target row numbers. -/
def windowPoint (K : Type*) [Field K] (n N a b : ℕ) (z : Fin (a+1) × Fin (b+1)) :
    K × K := (((n + z.1.val : ℕ) : K), ((N + z.2.val : ℕ) : K))

theorem windowPoint_targetRow (h : Left t n k) (H : Left t N m) (ha : a ≤ k) (hb : b ≤ m)
    (z : Fin (a+1) × Fin (b+1)) :
    windowPoint K n N a b z =
      (((targetRow h ha z.1).x : K), ((targetRow H hb z.2).x : K)) := rfl

theorem windowPoint_mem (K : Type*) [Field K] (k m n N a b : ℕ) :
    inWindow (k+a) (m+b) n N Finset.univ (windowPoint K n N a b) := by
  intro z _
  exact ⟨z.1.val, z.2.val, by omega, by omega, rfl⟩

variable [CharP K p]

theorem char_le_card (K : Type*) [Field K] [Fintype K] [CharP K p] :
    p ≤ Fintype.card K := by
  rw [← Fintype.card_fin p]
  apply Fintype.card_le_of_injective (fun z : Fin p => (z.val : K))
  intro i j h
  have hi := i.isLt
  exact Fin.ext (small_cast_injective (M := p-1) (by omega) (by omega) (by omega) h)

theorem window_card_lt (K : Type*) [Field K] [Fintype K] [CharP K p]
    (hk : 0 < k) (hm : 0 < m)
    (hp : lineThreshold B (k+a) (m+b) n N < p) :
    (Finset.univ : Finset (Fin (a+1) × Fin (b+1))).card < Fintype.card K := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h : (a+1) * (b+1) ≤ 4 * (k+a) * (m+b) := Nat.mul_le_mul (by omega) (by omega)
  exact (h.trans_lt (max_lt_iff.mp hp).1).trans_le (char_le_card K)

theorem targetRows_separated {f : Poly K}
    (h : Left t n k) (H : Left t N m) (ha : a ≤ k) (hb : b ≤ m)
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B * (k+a)) (hf₂ : f.degreeOf 1 ≤ B * (m+b))
    (hB : 0 < B) (hM : k+a ≤ m+b) (hlarge : 250000 * B ≤ m+b)
    (hp : lineThreshold B (k+a) (m+b) n N < p)
    (hfar : ¬ ∃ w, NearLine (2000 * B) m n N w) (d : ℕ) :
    separated (k+a) (m+b) Finset.univ (windowPoint K n N a b)
      (fun i : ↥(shiftBox (k+a) (m+b)) => translate i.val f) ∧
    good Finset.univ (windowPoint K n N a b) (axis K 0 (k+a) d) := by
  have hn : k+a ≤ n := by have := h.2; omega
  have hN : m+b ≤ N := by have := H.2; omega
  have hw := windowPoint_mem K k m n N a b
  exact ⟨separated_translates hf hf₁ hf₂ hB hM hlarge (by omega) hp hn hN hfar hw,
    good_axis hB hp hn hw d⟩

section Floor

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R] [FloorSemiring R]
variable {δ : R}

omit [CharP K p] in
theorem windowPoint_floorTarget (h : Left t n k) (H : Left t N m) (hδ : δ ≤ 1)
    (z : Fin (⌊δ * k⌋₊+1) × Fin (⌊δ * m⌋₊+1)) :
    windowPoint K n N ⌊δ * k⌋₊ ⌊δ * m⌋₊ z =
      (((floorTarget h hδ z.1).x : K), ((floorTarget H hδ z.2).x : K)) := rfl

theorem floorTargets_separated {f : Poly K}
    (h : Left t n k) (H : Left t N m) (hkm : k ≤ m) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B * (k+⌊δ * k⌋₊))
    (hf₂ : f.degreeOf 1 ≤ B * (m+⌊δ * m⌋₊))
    (hB : 0 < B) (hlarge : 250000 * B ≤ m)
    (hp : lineThreshold B (k+⌊δ * k⌋₊) (m+⌊δ * m⌋₊) n N < p)
    (hfar : ¬ ∃ w, NearLine (2000 * B) m n N w) (d : ℕ) :
    let a := ⌊δ * k⌋₊
    let b := ⌊δ * m⌋₊
    separated (k+a) (m+b) Finset.univ (windowPoint K n N a b)
      (fun i : ↥(shiftBox (k+a) (m+b)) => translate i.val f) ∧
    good Finset.univ (windowPoint K n N a b) (axis K 0 (k+a) d) := by
  have hab : ⌊δ * k⌋₊ ≤ ⌊δ * m⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkm) hδ₀)
  exact targetRows_separated h H (extra_le hδ k) (extra_le hδ m) hf hf₁ hf₂ hB
    (Nat.add_le_add hkm hab) (by omega) hp hfar d

end Floor

end Singmaster.Grid
