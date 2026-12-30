module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Two-slot contact counts

The full coefficient arrays and the coefficient arrays free at each mark
outnumber all prescribed low-degree coefficients. Finite pigeonhole produces
a nonzero source term.
-/

@[expose] public section

namespace Singmaster.Contact

open Fintype

/-- Pairs of natural exponents with sum strictly less than n. -/
abbrev Tri (n : ℕ) := Σ i : Fin (n+1), Fin i.val

theorem twice_card_tri (n : ℕ) : 2 * card (Tri n) = (n+1)*n := by
  simp only [Tri, card_sigma, card_fin]
  rw [Nat.mul_comm 2, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id_mul_two]
  rfl

abbrev Marks (h₁ h₂ : ℕ) := Fin h₁ × Fin h₂

/-- Counting equal images gives a nonzero coefficient vector subject to a prescribed
free subspace at each mark. It suffices that the coefficient group be finite. -/
theorem auxiliary {K I A L J : Type*} [Fintype K] [Nontrivial K] [AddCommGroup K]
    [Fintype I] [Fintype A] [Fintype L] [Fintype J]
    (h : card A * card L < card I + card A * card J)
    (translate : (I → K) →+ (A → L → K)) (save : (J → K) →+ (L → K))
    (hinj : Function.Injective save) :
    ∃ c, c ≠ 0 ∧ ∀ a, ∃ w, translate c a = save w := by
  classical
  let T : ((I → K) × (A → J → K)) → (A → L → K) :=
    fun z a => translate z.1 a - save (z.2 a)
  have less : card (A → L → K) < card ((I → K) × (A → J → K)) := by
    simp only [card_prod, card_fun, ← Nat.pow_mul, ← Nat.pow_add]
    rw [Nat.mul_comm (card L), Nat.mul_comm (card J)]
    exact (Nat.pow_lt_pow_iff_right one_lt_card).mpr h
  obtain ⟨⟨x, v⟩, ⟨y, w⟩, ne, eq⟩ := exists_ne_map_eq_of_card_lt T less
  have rel (a : A) : translate x a - save (v a) = translate y a - save (w a) :=
    congrFun eq a
  have ne' : x ≠ y := by
    rintro rfl
    exact ne (Prod.ext rfl (funext fun a => hinj (sub_right_inj.mp (rel a))))
  refine ⟨x-y, sub_ne_zero.mpr ne', fun a => ⟨v a - w a, ?_⟩⟩
  rw [map_sub, Pi.sub_apply, map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp (rel a)

end Singmaster.Contact
