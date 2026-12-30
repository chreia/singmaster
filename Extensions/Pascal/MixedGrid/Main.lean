module

public import Pascal.MixedGrid.Separation

/-!
# Rectangular transfer for two nearby binomial representations

The exponent and the minimum displacement depend only on the degree
constant. After choosing the window, one characteristic bound covers the
entire rectangle and all correction powers.
-/

@[expose] public section

namespace Singmaster.MixedGrid

open Singmaster.Affine (Poly axis good)
open Grid (windowPoint lineThreshold)
open Directions (Shift)

variable {a b d e M x y B p : ℕ}
variable {K : Type*} [Field K] [Fintype K] [CharP K p] {f : Poly K}

theorem mem_shifts {z : ℕ × ℕ} :
    z ∈ Grid.shiftBox (M/200) (M/200) ↔ z.1 ≤ M/10000 ∧ z.2 ≤ M/10000 := by
  rw [Grid.mem_shiftBox, Nat.div_div_eq_div_mul]

theorem window_card (K : Type*) [Field K] [Fintype K] [CharP K p]
    (_he : e ≤ d) (hM : M = d+3*e) (hB : 0 < B)
    (hlarge : 200000000*B ≤ d) (hp : threshold B M x y < p) :
    (Finset.univ : Finset (Fin (e+1) × Fin (e+1))).card < Fintype.card K := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hcard := Grid.char_le_card (p := p) K
  apply lt_of_le_of_lt _ ((max_lt_iff.mp (max_lt_iff.mp hp).1).1.trans_le hcard)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem window_good (K : Type*) [Field K] [CharP K p]
    (he : e ≤ d) (hM : M = d+3*e) (hB : 0 < B)
    (_hlarge : 200000000*B ≤ d) (hxy : x ≤ y) (hcl : Clear (1600000*B) d x y)
    (hp : threshold B M x y < p) (D : ℕ) :
    good Finset.univ (windowPoint K (y+d) (x+y+d+e) e e) (axis K 0 M D) := by
  have hp₁ := (max_lt_iff.mp hp).1
  have hx : 12*d < x :=
    (Nat.mul_le_mul_right d (by omega : 12 ≤ 1600000*B)).trans_lt hcl.1
  have hpt : lineThreshold (400*B) M (2*M) (y+d) (x+y+d+e) < p :=
    (line_mono le_rfl le_rfl le_rfl (by omega) (by omega)).trans_lt hp₁
  have hw : Grid.inWindow M (2*M) (y+d) (x+y+d+e) Finset.univ
      (windowPoint K (y+d) (x+y+d+e) e e) := by
    intro z _
    have hu := z.1.isLt
    have hv := z.2.isLt
    exact ⟨z.1.val,z.2.val,by omega,by omega,rfl⟩
  exact Grid.good_axis (by omega) hpt (by omega) hw D

/-- Apply the rectangular transfer under the arithmetic separation condition. -/
theorem transfer_of_clear (he : e ≤ d) (hM : M = d+3*e) (hB : 0 < B)
    (hlarge : 200000000*B ≤ d) (hxy : x ≤ y) (hcl : Clear (1600000*B) d x y)
    (hp : threshold B M x y < p) (hf : f ≠ 0)
    (hf₁ : f.degreeOf 0 ≤ B*M) (hf₂ : f.degreeOf 1 ≤ B*M) (D : ℕ) :
    Nonempty (Transfer B M D Finset.univ (windowPoint K (y+d) (x+y+d+e) e e) f) := by
  have hs := separated_window he hM hB hlarge hxy hcl hp hf hf₁ hf₂
  have hcard := Grid.char_le_card (p := p) K
  exact transfer D hf hf₁ hf₂ hs ((max_lt_iff.mp hp).2.trans_le hcard)
    (window_card K he hM hB hlarge hp)
    (window_good K he hM hB hlarge hxy hcl hp (2*D))

/-- An explicit exponent for the two original coordinates. -/
theorem transfer_window (ha : 0 < a) (hb : 0 < b) (h : Shift a b x y)
    (hd : d = a+b) (he : e ≤ d) (hM : M = d+3*e) (hB : 0 < B)
    (hlarge : 200000000*B ≤ d) (hx : d^(exponent B) < x)
    (hp : threshold B M x y < p) (hf : f ≠ 0)
    (hf₁ : f.degreeOf 0 ≤ B*M) (hf₂ : f.degreeOf 1 ≤ B*M) (D : ℕ) :
    Nonempty (Transfer B M D Finset.univ (windowPoint K (y+d) (x+y+d+e) e e) f) :=
  transfer_of_clear he hM hB hlarge h.range.2 (clear_explicit ha hb h hd hB hlarge hx)
    hp hf hf₁ hf₂ D

/-- The existential version depends only on the line exclusion theorem. -/
theorem transfer_power (B : ℕ) (hB : 0 < B) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {a b d e M x y : ℕ}, 0 < a → 0 < b → Shift a b x y →
      d = a+b → e ≤ d → M = d+3*e → 200000000*B ≤ d → d^A < x →
      ∀ {p : ℕ}, threshold B M x y < p →
      ∀ {K : Type*} [Field K] [Fintype K] [CharP K p] {f : Poly K},
      f ≠ 0 → f.degreeOf 0 ≤ B*M → f.degreeOf 1 ≤ B*M → ∀ D : ℕ,
      Nonempty (Transfer B M D Finset.univ (windowPoint K (y+d) (x+y+d+e) e e) f) := by
  obtain ⟨A,hA,hclear⟩ := clear_exponent (show 1 ≤ 1600000*B by omega)
  refine ⟨A,hA,?_⟩
  intro a b d e M x y ha hb h hd he hM hlarge hx p hp K _ _ _ f hf hf₁ hf₂ D
  exact transfer_of_clear he hM hB hlarge h.range.2 (hclear ha hb h hd (by omega) hx)
    hp hf hf₁ hf₂ D

end Singmaster.MixedGrid
