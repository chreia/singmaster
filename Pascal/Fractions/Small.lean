module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Tactic.Ring

/-!
# Small prime factors in a binomial coefficient

In rows through R² the product of all prime powers supported on primes
at most R is at most 2^(12R). The primorial bound suffices.
-/

@[expose] public section

namespace Singmaster.Fractions

open Finset

variable {R x m d p : ℕ}

theorem root_size (R : ℕ) : R^2 ≤ 2^(4 * R.sqrt) := by
  have h : R.sqrt + 1 ≤ 2^R.sqrt := Nat.lt_two_pow_self
  have hs := (Nat.lt_succ_sqrt R).le.trans (Nat.mul_le_mul h h)
  calc
    _ ≤ (2^R.sqrt * 2^R.sqrt)^2 := Nat.pow_le_pow_left hs _
    _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring

theorem small_product (P : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ R ∧ f p ≤ R^2) :
    ∏ p ∈ P, f p ≤ 2^(12 * R) := by
  let A := P.filter (fun p => p ≤ R.sqrt)
  let B := P.filter (fun p => ¬ p ≤ R.sqrt)
  have ha : A ⊆ Icc 1 R.sqrt := by
    intro p h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(hp p h1).1.pos,h2⟩
  have hb : B ⊆ R.primesLE := by
    intro p h
    have H := hp p (mem_filter.mp h).1
    exact Nat.mem_primesLE.mpr ⟨H.2.1,H.1⟩
  have h1 : ∏ p ∈ A, f p ≤ 2^(4*R) := by
    have hc : A.card ≤ R.sqrt := by simpa using card_le_card ha
    calc
      _ ≤ ∏ _p ∈ A, 2^(4*R.sqrt) :=
        prod_le_prod fun p h => (hp p (mem_filter.mp h).1).2.2.trans (root_size R)
      _ ≤ (2^(4*R.sqrt))^R.sqrt := by
        rw [prod_const]
        exact Nat.pow_le_pow_right (by positivity) hc
      _ ≤ _ := by
        rw [← pow_mul, mul_assoc]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sqrt_le _))
  have h2 : ∏ p ∈ B, f p ≤ 2^(8*R) := by
    have hc : ∏ p ∈ B, p ≤ 4^R := by
      refine le_trans ?_ (primorial_le_four_pow R)
      rw [primorial_eq_prod_primesLE]
      exact prod_le_prod_of_subset_of_one_le hb (fun _ h _ => (Nat.mem_primesLE.mp h).2.pos)
    calc
      _ ≤ ∏ p ∈ B, p^4 := by
        apply prod_le_prod
        intro p h
        obtain ⟨h1,h2⟩ := mem_filter.mp h
        have he : R < p*p := Nat.sqrt_lt.mp (lt_of_not_ge h2)
        refine (hp p h1).2.2.trans ((Nat.pow_le_pow_left he.le 2).trans_eq ?_)
        ring
      _ ≤ (4^R)^4 := by rw [prod_pow]; exact Nat.pow_le_pow_left hc _
      _ = _ := by rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [← prod_filter_mul_prod_filter_not P (fun p => p ≤ R.sqrt)]
  exact (Nat.mul_le_mul h1 h2).trans_eq (by rw [← pow_add]; congr 1; ring)

/-- Above the cutoff each prime can occur only once. -/
theorem large_prime_part (hm : m ≤ x) (hx : 0 < x) (hs : x ≤ R^2)
    (hd : 0 < d) (h : d ∣ x.choose m) :
    d ≤ 2^(12 * R) * ∏ p ∈ d.primeFactors with ¬p ≤ R, p := by
  have hf (p : ℕ) : d.factorization p ≤ (x.choose m).factorization p :=
    Nat.factorization_le_factorization_of_dvd_right h hd.ne' (Nat.choose_pos hm).ne'
  have he := Nat.prod_primeFactors_pow_factorization hd.ne'
  rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ R)] at he
  apply he.le.trans
  apply Nat.mul_le_mul
  · apply small_product
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors h1
    exact ⟨hpr,h2,(Nat.pow_le_pow_right hpr.pos (hf p)).trans
      ((Nat.pow_factorization_choose_le hx).trans hs)⟩
  · apply prod_le_prod
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors h1
    have hbig := hs.trans_lt (Nat.pow_lt_pow_left (lt_of_not_ge h2) (by decide : 2 ≠ 0))
    exact (Nat.pow_le_pow_right hpr.pos
      ((hf p).trans (Nat.factorization_choose_le_one hbig))).trans_eq (pow_one p)

end Singmaster.Fractions
