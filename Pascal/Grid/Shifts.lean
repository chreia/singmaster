module

public import Pascal.Grid.Separation
public import Pascal.Affine.Split

/-!
# The translated family on a rectangular target window
-/

@[expose] public section

noncomputable section

namespace Singmaster.Grid

open MvPolynomial
open Singmaster.Affine (Poly axis good separated misses)
open Singmaster.Products (P map_P)

variable {K : Type*} [Field K]

theorem degreeOf_shift_le (i : Fin 2) (r s : K) (f : Poly K) :
    (shift r s f).degreeOf i ≤ f.degreeOf i := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro e he
  rw [monomial_eq, map_mul, shift_C, Finsupp.prod, map_prod]
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_C, zero_add]
  apply (degreeOf_prod_le _ _ _).trans
  have hX (j : Fin 2) :
      (shift r s (X j)).degreeOf i ≤ if i = j then 1 else 0 := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [shift_X₀]
      exact (degreeOf_add_le _ _ _).trans (by simp [degreeOf_X])
    · rw [shift_X₁]
      exact (degreeOf_add_le _ _ _).trans (by simp [degreeOf_X])
  calc
    _ ≤ ∑ j ∈ e.support, e j * (if i = j then 1 else 0) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_pow]
      exact (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hX j))
    _ ≤ e i := by simp [mul_ite]; split <;> omega
    _ ≤ _ := monomial_le_degreeOf _ he

@[simp] theorem degreeOf_shift (i : Fin 2) (r s : K) (f : Poly K) :
    (shift r s f).degreeOf i = f.degreeOf i := by
  apply Nat.le_antisymm (degreeOf_shift_le i r s f)
  simpa [shift_shift] using degreeOf_shift_le i (-r) (-s) (shift r s f)

@[simp] theorem degreeOf_translate (i : Fin 2) (z : ℕ × ℕ) (f : Poly K) :
    (translate z f).degreeOf i = f.degreeOf i :=
  degreeOf_shift i _ _ f

@[simp] theorem translate_ne_zero (z : ℕ × ℕ) {f : Poly K} :
    translate z f ≠ 0 ↔ f ≠ 0 :=
  map_ne_zero_iff (shiftEquiv (-(z.1 : K)) (-(z.2 : K)))
    (shiftEquiv _ _).injective

variable {τ : Type*} {T : Finset τ} {φ : τ → K × K}
  {B M₁ M₂ m n N p : ℕ}

/-- Each target is obtained by a nonnegative displacement of the specified rows. -/
def inWindow (M₁ M₂ n N : ℕ) (T : Finset τ) (φ : τ → K × K) : Prop :=
  ∀ t ∈ T, ∃ u v : ℕ, u ≤ M₁ ∧ v ≤ M₂ ∧
    φ t = (((n+u : ℕ) : K), ((N+v : ℕ) : K))

variable [CharP K p]

theorem separated_translates {f : Poly K}
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B * M₁) (hf₂ : f.degreeOf 1 ≤ B * M₂)
    (hB : 0 < B) (hM : M₁ ≤ M₂) (hlarge : 250000 * B ≤ M₂) (hm : M₂ ≤ 2 * m)
    (hp : lineThreshold B M₁ M₂ n N < p) (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hfar : ¬ ∃ w, NearLine (2000 * B) m n N w) (hw : inWindow M₁ M₂ n N T φ) :
    separated M₁ M₂ T φ (fun i : ↥(shiftBox M₁ M₂) => translate i.val f) := by
  intro q hq hd hmiss t ht
  unfold misses at hmiss
  push Not at hmiss
  obtain ⟨i, hi, j, hj, hz⟩ := hmiss
  obtain ⟨u,v,hu,hv,he⟩ := hw t ht
  rw [he]
  exact no_common_factor hf hf₁ hf₂ hB hM hlarge hm hp hn hN hfar hq
    (fun z hz => hd ⟨z,hz⟩) hi hj hz hu hv

theorem good_axis (hB : 0 < B) (hp : lineThreshold B M₁ M₂ n N < p)
    (hn : M₁ ≤ n) (hw : inWindow M₁ M₂ n N T φ) (d : ℕ) :
    good T φ (axis K 0 M₁ d) := by
  have hp₁ : n + M₁ < p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 500 * B by omega)).trans_lt
      ((Nat.le_add_right _ _).trans_lt (max_lt_iff.mp hp).2)
  intro t ht
  obtain ⟨u,v,hu,hv,he⟩ := hw t ht
  rw [he, axis, map_pow, map_P, atPoint_X, xy_zero]
  apply pow_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply sub_ne_zero.mpr
  intro he
  have he' := small_cast_injective (by omega) (by omega) hp₁ he
  omega

end Singmaster.Grid
