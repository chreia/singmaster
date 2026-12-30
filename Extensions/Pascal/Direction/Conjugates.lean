module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Conjugate directions over an algebraic closure

A real algebraic number of degree at least three is the image of three
distinct elements of any algebraic closure under suitable complex embeddings.
-/

@[expose] public section

namespace Singmaster.Directions

open Polynomial

/-- Three distinct conjugates, each with an embedding carrying it to the
specified real value. -/
theorem conjugates {k : Type} [Field k] [Algebra ℚ k] [IsAlgClosure ℚ k]
    {r : ℝ} (hr : IsAlgebraic ℚ r) (hd : 3 ≤ (minpoly ℚ r).natDegree) :
    ∃ z : Fin 3 → k, Function.Injective z ∧ ∀ i, ∃ σ : k →ₐ[ℚ] ℂ, σ (z i) = (r : ℂ) := by
  classical
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  have hi : IsIntegral ℚ r := hr.isIntegral
  have hn : Fintype.card (Fin 3) ≤ Fintype.card ((minpoly ℚ r).rootSet k) := by
    rw [Fintype.card_fin, card_rootSet_eq_natDegree
      (minpoly.irreducible hi).separable (IsAlgClosed.splits _)]
    exact hd
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => ?_⟩
  have hmin : minpoly ℚ r = minpoly ℚ (e i).val :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi)
      (mem_rootSet.mp (e i).property).2 (minpoly.monic hi)
  change (r : ℂ) ∈ Set.range (fun σ : k →ₐ[ℚ] ℂ => σ (e i).val)
  rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly, ← hmin]
  refine mem_rootSet.mpr ⟨minpoly.ne_zero hi, ?_⟩
  change aeval (algebraMap ℝ ℂ r) (minpoly ℚ r) = 0
  rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]

end Singmaster.Directions
