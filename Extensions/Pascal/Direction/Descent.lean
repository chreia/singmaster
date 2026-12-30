module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Projection to rational coefficients

Apply a rational linear functional to each coefficient. Choosing it to
preserve one nonzero coefficient keeps the polynomial nonzero, and the
projection commutes with evaluation at natural numbers.
-/

@[expose] public section

namespace Singmaster.Directions

open MvPolynomial

/-- A bivariate polynomial over an extension of the rationals has a
nonzero rational projection of no larger total degree that still
vanishes at each of its natural points. -/
theorem project {k : Type} [Field k] [CharZero k] [Algebra ℚ k]
    (P : MvPolynomial (Fin 2) k) (hne : P ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      (G.map (algebraMap ℚ k)).totalDegree ≤ P.totalDegree ∧
      ∀ a b : ℕ, eval ![(a : k), (b : k)] P = 0 →
        eval ![(a : k), (b : k)] (G.map (algebraMap ℚ k)) = 0 := by
  classical
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hd
  let G : MvPolynomial (Fin 2) ℚ :=
    .ofCoeff (Finsupp.mapRange f (map_zero f) (AddMonoidAlgebra.coeff P))
  have hG (m : Fin 2 →₀ ℕ) : G.coeff m = f (P.coeff m) := rfl
  let φ : k →ₗ[ℚ] k := (Algebra.linearMap ℚ k).comp f
  have hc (m : Fin 2 →₀ ℕ) : (G.map (algebraMap ℚ k)).coeff m = φ (P.coeff m) := by
    rw [coeff_map, hG]
    rfl
  have hs : (G.map (algebraMap ℚ k)).support ⊆ P.support := by
    intro m hm
    rw [mem_support_iff, hc] at hm
    exact mem_support_iff.mpr fun h => hm (h ▸ map_zero φ)
  refine ⟨G, ?_, totalDegree_le_of_support_subset hs, fun a b hab => ?_⟩
  · intro h
    apply hf
    rw [← hG, h]
    rfl
  · suffices eval ![(a : k), (b : k)] (G.map (algebraMap ℚ k)) =
        φ (eval ![(a : k), (b : k)] P) by rw [this, hab, map_zero]
    rw [eval_eq', eval_eq', map_sum]
    refine (Finset.sum_subset hs ?_).trans ?_
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hc, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul,
        mul_comm (φ _), mul_comm (P.coeff _), ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

end Singmaster.Directions
