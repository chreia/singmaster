module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Recovering a product from power sums

Newton's recursion recovers the elementary symmetric functions as soon as
the first k positive integers are units. Expanding the product by the size
of a subset works over any commutative ring, including prime power rings.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Finset MvPolynomial

variable {k : ℕ} {R : Type*} [CommRing R] {x y : Fin k → R}

private theorem evaluated_newton (x : Fin k → R) (n : ℕ) :
    (n : R) * eval x (esymm (Fin k) R n) = (-1 : R) ^ (n+1) *
      ∑ a ∈ antidiagonal n with a.1 < n,
        (-1 : R) ^ a.1 * eval x (esymm (Fin k) R a.1) * (∑ i, x i ^ a.2) := by
  simpa only [psum, map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, eval_X]
    using congrArg (eval x) (mul_esymm_eq_sum (Fin k) R n)

theorem esymm_of_sums
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ k → IsUnit (j : R))
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∑ i, x i ^ j = ∑ i, y i ^ j)
    (n : ℕ) (hn : n ≤ k) :
    eval x (esymm (Fin k) R n) = eval y (esymm (Fin k) R n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · rw [h, esymm_zero, map_one, map_one]
    apply (hu n (by omega) hn).mul_right_inj.mp
    rw [evaluated_newton, evaluated_newton]
    apply congrArg ((-1 : R) ^ (n+1) * ·)
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ht,hlt⟩ := mem_filter.mp ha
    have he := mem_antidiagonal.mp ht
    rw [ih a.1 hlt (hlt.le.trans hn), hs a.2 (by omega) (by omega)]

private theorem prod_sub (x : Fin k → R) (z : R) :
    ∏ i, (x i - z) =
      ∑ j ∈ range (k+1), eval x (esymm (Fin k) R j) * (-z)^(k-j) := by
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add x (fun _ => -z), sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun j _ => ?_
  simp only [esymm, map_sum, map_prod, eval_X, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hu,hj⟩ := mem_powersetCard.mp ht
  rw [prod_const, card_sdiff_of_subset hu, hj, card_univ, Fintype.card_fin]

theorem prod_sub_of_sums
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ k → IsUnit (j : R))
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∑ i, x i ^ j = ∑ i, y i ^ j)
    (z : R) : ∏ i, (x i - z) = ∏ i, (y i - z) := by
  rw [prod_sub, prod_sub]
  refine sum_congr rfl fun j hj => ?_
  rw [esymm_of_sums hu hs j (Nat.le_of_lt_succ (mem_range.mp hj))]

end Singmaster.Vinogradov
