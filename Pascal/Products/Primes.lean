module

public import Pascal.Products.LogPower
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# Many simulation primes from one central binomial coefficient

For large H the central coefficient in row 2 floor(H^7/2) has more
than 3H^6 distinct prime factors. Each is at most H^7. Discarding primes
below H^6 and divisors of the common value leaves enough admissible primes.
-/

@[expose] public section

namespace Singmaster.Products

variable {H t n k p : ℕ}

theorem factor_count_le_log (ht : 0 < t) : t.primeFactors.card ≤ Nat.log2 t := by
  apply (Nat.le_log2 ht.ne').mpr
  apply le_trans _ (Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t))
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)

theorem choose_le_prime_count_power (hn : 0 < n) (hk : k ≤ n) :
    n.choose k ≤ n^(n.choose k).primeFactors.card := by
  have he := Nat.prod_primeFactors_pow_factorization (Nat.choose_pos hk).ne'
  apply le_trans (le_of_eq he)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.pow_factorization_choose_le hn)

theorem choose_prime_le (hn : 0 < n) (hp : p ∈ (n.choose k).primeFactors) : p ≤ n := by
  obtain ⟨hprime,hd,hpos⟩ := Nat.mem_primeFactors.mp hp
  have hv := hprime.factorization_pos_of_dvd hpos hd
  exact (Nat.le_self_pow hv.ne' _).trans (Nat.pow_factorization_choose_le hn)

theorem central_lower (hn : 0 < n) : 2^n ≤ (2*n).choose n := by
  have h : Left ((2*n).choose n) (2*n) n := ⟨⟨hn, by omega, rfl⟩, le_rfl⟩
  exact (Nat.le_log2 (Nat.choose_pos (show n ≤ 2*n by omega)).ne').mp h.index_le_log2

def centerCoefficient (H : ℕ) : ℕ := (2*(H^7/2)).choose (H^7/2)

theorem centerCoefficient_many (hH : 2 ≤ H) (he : expThreshold 84 ≤ H) :
    3*H^6 < (centerCoefficient H).primeFactors.card := by
  let m := H^7 / 2
  have h₇ : 2 ≤ H^7 := hH.trans (Nat.le_self_pow (by decide : 7 ≠ 0) _)
  have hm : 0 < m := by unfold m; omega
  have hm₁ : 2*m ≤ H^7 := Nat.mul_div_le _ _
  have hm₂ : H^7 ≤ 4*m := by unfold m; omega
  have h₀ : H^84 < 2^H :=
    (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide : 84 ≠ 0)).trans_le
      (pow_succ_le_two_pow he)
  by_contra! h
  have hu : (2*m).choose m ≤ (H^7)^(3*H^6) := by
    have hc := choose_le_prime_count_power (n := 2*m) (k := m) (by omega) (by omega)
    exact hc.trans ((Nat.pow_le_pow_left hm₁ _).trans (Nat.pow_le_pow_right (by omega) h))
  have hpow := Nat.pow_le_pow_left ((central_lower hm).trans hu) 4
  have heq : ((H^7)^(3*H^6))^4 = (H^84)^(H^6) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    ring
  rw [heq, ← Nat.pow_mul] at hpow
  have hstrict := Nat.pow_lt_pow_left h₀ (pow_ne_zero 6 (by omega : H ≠ 0))
  rw [← Nat.pow_mul 2, show H * H^6 = H^7 by ring] at hstrict
  exact hstrict.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (by rw [Nat.mul_comm m]; exact hm₂ : H^7 ≤ m * 4)).trans hpow)

def simulationPrimes (H t : ℕ) : Finset ℕ :=
  (centerCoefficient H).primeFactors.filter (fun p => H^6 ≤ p ∧ ¬ p ∣ t)

theorem mem_simulationPrimes (hH : 2 ≤ H) (hp : p ∈ simulationPrimes H t) :
    p.Prime ∧ H^6 ≤ p ∧ p ≤ H^7 ∧ ¬ p ∣ t := by
  obtain ⟨hf,hlo,hnd⟩ := Finset.mem_filter.mp hp
  have h₇ : 2 ≤ H^7 := hH.trans (Nat.le_self_pow (by decide : 7 ≠ 0) _)
  have hu : p ≤ 2*(H^7/2) := choose_prime_le (by omega) (k := H^7/2) hf
  exact ⟨Nat.prime_of_mem_primeFactors hf, hlo, hu.trans (Nat.mul_div_le _ _), hnd⟩

theorem simulationPrimes_many (hH : 2 ≤ H) (he : expThreshold 84 ≤ H)
    (ht : 0 < t) (hl : Nat.log2 t ≤ H) :
    H^6 < (simulationPrimes H t).card := by
  have hs : (centerCoefficient H).primeFactors ⊆
      simulationPrimes H t ∪ (Finset.range (H^6) ∪ t.primeFactors) := by
    intro p hp
    by_cases hlow : p < H^6
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr hlow))
    by_cases hd : p ∣ t
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, ht.ne'⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, le_of_not_gt hlow, hd⟩)
  have hsub := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_range] at hsub
  have ht' := (factor_count_le_log ht).trans hl
  have h₆ : H ≤ H^6 := Nat.le_self_pow (by decide : 6 ≠ 0) _
  have := centerCoefficient_many hH he
  omega

theorem simulationPrimes_lower (hH : 2 ≤ H) (he : expThreshold 84 ≤ H)
    (ht : 0 < t) (hl : bits t ≤ H) : H^3 ≤ (simulationPrimes H t).card :=
  (Nat.pow_le_pow_right (by omega : 0 < H) (by decide : 3 ≤ 6)).trans
    (simulationPrimes_many hH he ht ((Nat.le_succ _).trans hl)).le

theorem simulation_modulus {A s : ℕ} (hH : 2 ≤ H) (hl : bits t ≤ H)
    (hu : H ≤ bits t ^ A) (hs : 0 < s) (hp : p ∈ simulationPrimes H t) :
    bits t ≤ p^s ∧ p^s ≤ bits t ^ ((A*7)*s) ∧ (p^s).Coprime t := by
  obtain ⟨hprime,h₀,h₁,hnd⟩ := mem_simulationPrimes hH hp
  have hlow := (Nat.le_self_pow (by decide : 6 ≠ 0) H).trans h₀
  refine ⟨hl.trans (hlow.trans (Nat.le_self_pow hs.ne' p)), ?_,
    (hprime.coprime_pow_of_not_dvd hnd).symm⟩
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left (h₁.trans (Nat.pow_le_pow_left hu 7)) _

end Singmaster.Products
