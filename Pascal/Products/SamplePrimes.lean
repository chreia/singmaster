module

public import Pascal.Products.Schedule

/-!
# The simulation set at bit length b

The central binomial coefficient in row 2 b^5 has at least 4 b^3
distinct prime factors for b ≥ 24. We keep only primes above b^3
which are coprime to t. Their squares are at most b^12.
-/

@[expose] public section

namespace Singmaster.Products

variable {b t p : ℕ}

def sampleCoefficient (b : ℕ) : ℕ := (2*b^5).choose (b^5)

theorem sample_count (hb : 24 ≤ b) :
    4*b^3 ≤ (sampleCoefficient b).primeFactors.card := by
  let n := b^5
  let r := (sampleCoefficient b).primeFactors.card
  have hp : 0 < b := by omega
  have hn : 0 < n := Nat.pow_pos hp
  have h₁ : 2*n ≤ 2^(6*b) := by
    have hu : 2*n ≤ b^6 := by
      rw [show b^6 = b*b^5 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have hh : b ≤ 2^b := (Nat.lt_pow_self (by decide : 1 < 2)).le
    exact hu.trans (by rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hh _)
  have h₂ : 2^n ≤ (2^(6*b))^r := by
    apply (central_lower hn).trans
    exact (choose_le_prime_count_power (by omega) (by omega)).trans
      (Nat.pow_le_pow_left h₁ _)
  rw [← Nat.pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h₂
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 6*b)
  calc
    6*b*(4*b^3) = 24*b^4 := by ring
    _ ≤ b*b^4 := Nat.mul_le_mul_right _ hb
    _ = n := by unfold n; ring
    _ ≤ _ := h₂

def samplePrimes (t : ℕ) : Finset ℕ :=
  (sampleCoefficient (bits t)).primeFactors.filter (fun p => bits t ^ 3 < p ∧ ¬ p ∣ t)

theorem mem_samplePrimes (hb : 24 ≤ bits t) (hp : p ∈ samplePrimes t) :
    p.Prime ∧ bits t ^ 3 < p ∧ p ≤ bits t ^ 6 ∧ ¬ p ∣ t := by
  obtain ⟨hf,hlo,hnd⟩ := Finset.mem_filter.mp hp
  have hn : 0 < bits t ^ 5 := Nat.pow_pos (by omega)
  have hu : p ≤ 2*bits t ^ 5 := choose_prime_le (by omega) (k := bits t ^ 5) hf
  refine ⟨Nat.prime_of_mem_primeFactors hf, hlo, hu.trans ?_, hnd⟩
  rw [show bits t ^ 6 = bits t * bits t ^ 5 by ring]
  exact Nat.mul_le_mul_right _ (by omega)

theorem samplePrimes_many (ht : 0 < t) (hb : 24 ≤ bits t) :
    bits t ^ 3 ≤ (samplePrimes t).card := by
  have hs : (sampleCoefficient (bits t)).primeFactors ⊆
      samplePrimes t ∪ (Finset.range (bits t^3+1) ∪ t.primeFactors) := by
    intro p hp
    by_cases hlow : p ≤ bits t^3
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hlow)))
    by_cases hd : p ∣ t
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, ht.ne'⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, lt_of_not_ge hlow, hd⟩)
  have hsub := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_range] at hsub
  have ht' : t.primeFactors.card < bits t := Nat.lt_succ_of_le (factor_count_le_log ht)
  have h₃ := Nat.le_self_pow (by decide : 3 ≠ 0) (bits t)
  have := sample_count hb
  omega

theorem sample_modulus (hb : 24 ≤ bits t) (hp : p ∈ samplePrimes t) :
    bits t ≤ p^2 ∧ p^2 ≤ bits t ^ 12 ∧ (p^2).Coprime t := by
  obtain ⟨hprime,hlo,hhi,hnd⟩ := mem_samplePrimes hb hp
  refine ⟨(Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (hlo.le.trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)), ?_, (hprime.coprime_pow_of_not_dvd hnd).symm⟩
  rw [show 12 = 6*2 by decide, Nat.pow_mul]
  exact Nat.pow_le_pow_left hhi 2

end Singmaster.Products
