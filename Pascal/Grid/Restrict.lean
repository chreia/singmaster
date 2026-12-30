module

public import Pascal.Grid.NearLine
public import Pascal.Affine.Rect
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Restricting an irreducible polynomial to a line

Vanishing on a whole prime-field orbit implies vanishing on a line. A
linear equation for that line then divides the polynomial by substitution.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Grid

open MvPolynomial
open Singmaster.Affine (Poly)

variable {K : Type*} [Field K]

/-- Two coordinates with the first in slot zero. -/
def xy {A : Type*} (x y : A) (i : Fin 2) : A := if i = 0 then x else y

@[simp] theorem xy_zero {A : Type*} (x y : A) : xy x y 0 = x := rfl
@[simp] theorem xy_one {A : Type*} (x y : A) : xy x y 1 = y := rfl

def atPoint (x y : K) : Poly K →+* K := eval (xy x y)

@[simp] theorem atPoint_C (x y r : K) : atPoint x y (C r) = r := by simp [atPoint]
@[simp] theorem atPoint_X (x y : K) (i : Fin 2) : atPoint x y (X i) = xy x y i :=
  eval_X _

/-- Restriction to the line through (x,y) in direction (r,s). -/
def onLine (x y r s : K) : Poly K →+* Polynomial K :=
  eval₂Hom Polynomial.C (xy (Polynomial.C x + Polynomial.C r * Polynomial.X)
    (Polynomial.C y + Polynomial.C s * Polynomial.X))

@[simp] theorem onLine_C (x y r s u : K) : onLine x y r s (C u) = Polynomial.C u :=
  eval₂Hom_C _ _ _

@[simp] theorem onLine_X₀ (x y r s : K) :
    onLine x y r s (X 0) = Polynomial.C x + Polynomial.C r * Polynomial.X :=
  eval₂Hom_X' _ _ _

@[simp] theorem onLine_X₁ (x y r s : K) :
    onLine x y r s (X 1) = Polynomial.C y + Polynomial.C s * Polynomial.X :=
  eval₂Hom_X' _ _ _

theorem eval_onLine (x y r s t : K) (f : Poly K) :
    (onLine x y r s f).eval t = atPoint (x+r*t) (y+s*t) f := by
  induction f using MvPolynomial.induction_on with
  | C u => simp
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, hf, map_mul, atPoint_X]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp

private theorem degree_restrict_le (φ : Poly K →+* Polynomial K)
    (hC : ∀ x : K, φ (C x) = Polynomial.C x) (f : Poly K) :
    (φ f).natDegree ≤ f.degreeOf 0 * (φ (X 0)).natDegree +
      f.degreeOf 1 * (φ (X 1)).natDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  have hm : monomial u (f.coeff u) =
      C (f.coeff u) * X 0 ^ u 0 * X 1 ^ u 1 := by
    rw [← Affine.bi_recover (i := 0) (j := 1) (by decide) u]
    simp only [Affine.bi_i (show (0 : Fin 2) ≠ 1 by decide),
      Affine.bi_j (show (0 : Fin 2) ≠ 1 by decide)]
    rw [Affine.bi, monomial_add_single,
      show Finsupp.single (0 : Fin 2) (u 0) =
        (0 : Fin 2 →₀ ℕ) + Finsupp.single 0 (u 0) by simp, monomial_add_single]
    rfl
  rw [hm, map_mul, map_mul, map_pow, map_pow, hC]
  apply Polynomial.natDegree_mul_le.trans
  apply Nat.add_le_add
  · apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_right _ (monomial_le_degreeOf _ hu)
  · rw [Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_right _ (monomial_le_degreeOf _ hu)

private theorem affine_degree (x r : K) :
    (Polynomial.C x + Polynomial.C r * Polynomial.X).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact Polynomial.natDegree_mul_le.trans (by simp)

theorem degree_onLine (x y r s : K) (f : Poly K) :
    (onLine x y r s f).natDegree ≤ f.degreeOf 0 + f.degreeOf 1 := by
  apply (degree_restrict_le (onLine x y r s) (onLine_C _ _ _ _) f).trans
  rw [onLine_X₀, onLine_X₁]
  simpa only [Nat.mul_one] using Nat.add_le_add
    (Nat.mul_le_mul_left (f.degreeOf 0) (affine_degree x r))
    (Nat.mul_le_mul_left (f.degreeOf 1) (affine_degree y s))

theorem degree_horizontal (x y : K) (f : Poly K) :
    (onLine x y 1 0 f).natDegree ≤ f.degreeOf 0 := by
  apply (degree_restrict_le (onLine x y 1 0) (onLine_C _ _ _ _) f).trans
  rw [onLine_X₀, onLine_X₁]
  simp only [map_zero, zero_mul, add_zero, Polynomial.natDegree_C, Nat.mul_zero]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (f.degreeOf 0) (affine_degree x 1)

/-- Orbit lengths are counted only in the prime subfield. -/
theorem onLine_eq_zero_of_orbit {p : ℕ} [CharP K p] {x y r s : K} {f : Poly K}
    (hdeg : f.degreeOf 0 + f.degreeOf 1 < p)
    (hzero : ∀ i : ℕ, atPoint (x + r * i) (y + s * i) f = 0) :
    onLine x y r s f = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin p => (i.val : K))
  · intro i j he
    exact Fin.ext (small_cast_injective (M := p-1) (by omega) (by omega) (by omega) he)
  · intro i
    rw [eval_onLine]
    exact hzero i.val
  · rw [Fintype.card_fin]
    exact (degree_onLine x y r s f).trans_lt hdeg

end Singmaster.Grid
