module

public import Pascal.Products.Roots
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# A polynomial partition of unity at the roots of the factorial

For every positive exponent a, the powers of the products with one root
deleted generate the unit ideal with multipliers of degree below a.
The proof chooses the local inverses by monic remainder and compares
the degree of their sum with the degree of the full product.
-/

@[expose] public section

namespace Singmaster.Products

open Polynomial Finset

variable {M a j k p : ℕ}

section Degree

variable (R : Type*) [CommRing R] [Nontrivial R]

theorem natDegree_P (M : ℕ) : (P M (X : R[X])).natDegree = M := by
  simpa only [P, C_eq_natCast, Finset.card_range] using
    natDegree_finsetProd_X_sub_C_eq_card (Finset.range M) (fun i => (i : R))

theorem natDegree_Q (hj : j < M) : (Q M j (X : R[X])).natDegree = M - 1 := by
  simpa only [Q, C_eq_natCast, Finset.card_erase_of_mem (Finset.mem_range.mpr hj),
    Finset.card_range] using natDegree_finsetProd_X_sub_C_eq_card
      ((Finset.range M).erase j) (fun i => (i : R))

end Degree

section Local

variable {K : Type*} [Field K]

theorem linear_coprime (hinj : ∀ i < M, ∀ k < M, (i : K) = k → i = k)
    (hj : j < M) (hk : k < M) (hne : j ≠ k) :
    IsCoprime (X - (j : K[X])) (X - (k : K[X])) := by
  rw [← C_eq_natCast, ← C_eq_natCast]
  exact isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.mpr (fun e => hne (hinj j hj k hk e))).isUnit

theorem Q_coprime (hinj : ∀ i < M, ∀ k < M, (i : K) = k → i = k) (hj : j < M) :
    IsCoprime (Q M j (X : K[X])) (X - (j : K[X])) := by
  apply IsCoprime.prod_left
  intro i hi
  have h := Finset.mem_erase.mp hi
  exact linear_coprime hinj (Finset.mem_range.mp h.2) hj h.1

theorem linear_dvd_Q (K : Type*) [Field K] (hj : j < M) (hjk : j ≠ k) :
    X - (j : K[X]) ∣ Q M k (X : K[X]) :=
  Finset.dvd_prod_of_mem (fun i : ℕ => X - (i : K[X]))
    (Finset.mem_erase.mpr ⟨hjk, Finset.mem_range.mpr hj⟩)

/-- The inverse of the complementary product modulo a power of the omitted factor. -/
theorem exists_local_inverse (hinj : ∀ i < M, ∀ k < M, (i : K) = k → i = k)
    (hj : j < M) (ha : 0 < a) :
    ∃ f : K[X], f.natDegree < a ∧
      (X - (j : K[X])) ^ a ∣ f * Q M j (X : K[X]) ^ a - 1 := by
  let U := (X - (j : K[X])) ^ a
  let W := Q M j (X : K[X]) ^ a
  have hco : IsCoprime W U := (Q_coprime hinj hj).pow
  obtain ⟨f, g, hfg⟩ := hco
  have hm : U.Monic := by
    unfold U
    rw [← C_eq_natCast]
    exact (monic_X_sub_C (j : K)).pow _
  have hd : U.natDegree = a := by
    unfold U
    rw [← C_eq_natCast, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hne : U ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hd
    omega
  refine ⟨f %ₘ U, hd ▸ natDegree_modByMonic_lt f hm hne, ?_⟩
  change U ∣ f %ₘ U * W - 1
  rw [modByMonic_eq_sub_mul_div, sub_mul, sub_right_comm]
  refine dvd_sub ?_ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [← hfg, sub_add_cancel_left]
  exact dvd_neg.mpr (dvd_mul_left _ _)

theorem prod_dvd_of_linear_dvd (hinj : ∀ i < M, ∀ k < M, (i : K) = k → i = k)
    {f : K[X]} (h : ∀ j ∈ Finset.range M, (X - (j : K[X])) ^ a ∣ f) :
    P M (X : K[X]) ^ a ∣ f := by
  rw [P, ← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime ?_ h
  intro i hi k hk hne
  exact (linear_coprime hinj (Finset.mem_range.mp hi) (Finset.mem_range.mp hk) hne).pow

end Local

/-- An identity in the polynomial ring, before any choice of evaluation point. -/
theorem exists_Q_pow_sum (K : Type*) [Field K] (hM : 0 < M) (ha : 0 < a)
    (hinj : ∀ i < M, ∀ k < M, (i : K) = k → i = k) :
    ∃ h : ℕ → K[X], (∀ j ∈ Finset.range M, (h j).natDegree < a) ∧
      ∑ j ∈ Finset.range M, h j * Q M j (X : K[X]) ^ a = 1 := by
  classical
  have hlocal (j : ℕ) : ∃ f : K[X], j < M → f.natDegree < a ∧
      (X - (j : K[X])) ^ a ∣ f * Q M j (X : K[X]) ^ a - 1 := by
    by_cases hj : j < M
    · obtain ⟨f, hf⟩ := exists_local_inverse hinj hj ha
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose h hh using hlocal
  refine ⟨h, fun j hj => (hh j (Finset.mem_range.mp hj)).1, ?_⟩
  let F := fun j => h j * Q M j (X : K[X]) ^ a
  have hdvd : P M (X : K[X]) ^ a ∣ (∑ j ∈ Finset.range M, F j) - 1 := by
    apply prod_dvd_of_linear_dvd hinj
    intro j hj
    rw [← Finset.sum_erase_add _ F hj, add_sub_assoc]
    refine dvd_add (Finset.dvd_sum ?_) (hh j (Finset.mem_range.mp hj)).2
    intro k hk
    exact dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd (linear_dvd_Q K (Finset.mem_range.mp hj)
        (Finset.mem_erase.mp hk).1.symm) _) _
  have hdeg : (∑ j ∈ Finset.range M, F j).natDegree ≤ a*M-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have hjM := Finset.mem_range.mp hj
    have hd := (hh j hjM).1
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow, natDegree_Q K hjM]
    have he : a * (M - 1) + a = a * M := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hM]
    omega
  apply sub_eq_zero.mp
  by_contra hne
  have hlow := natDegree_le_of_dvd hdvd hne
  rw [natDegree_pow, natDegree_P K] at hlow
  have hu := hlow.trans (natDegree_sub_le _ _)
  rw [natDegree_one, Nat.max_zero] at hu
  have := Nat.mul_pos ha hM
  omega

theorem natCast_injective_below (K : Type*) [Field K] [CharP K p] (hMp : M ≤ p) :
    ∀ i < M, ∀ k < M, (i : K) = k → i = k := by
  intro i hi k hk he
  have h := (CharP.cast_eq_iff_mod_eq K p).mp he
  rwa [Nat.mod_eq_of_lt (hi.trans_le hMp), Nat.mod_eq_of_lt (hk.trans_le hMp)] at h

theorem exists_Q_pow_sum_charP (K : Type*) [Field K] [CharP K p] (hM : 0 < M)
    (ha : 0 < a) (hMp : M ≤ p) :
    ∃ h : ℕ → K[X], (∀ j ∈ Finset.range M, (h j).natDegree < a) ∧
      ∑ j ∈ Finset.range M, h j * Q M j (X : K[X]) ^ a = 1 :=
  exists_Q_pow_sum K hM ha (natCast_injective_below K hMp)

/-- The same polynomial multipliers work simultaneously for every evaluation. -/
theorem map_Q_pow_sum {K R : Type*} [Field K] [CommRing R] {h : ℕ → K[X]}
    (he : ∑ j ∈ Finset.range M, h j * Q M j (X : K[X]) ^ a = 1) (φ : K[X] →+* R) :
    ∑ j ∈ Finset.range M, φ (h j) * Q M j (φ X) ^ a = 1 := by
  simpa only [map_sum, map_mul, map_pow, map_Q, map_one] using congrArg φ he

end Singmaster.Products
