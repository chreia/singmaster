module

public import Pascal.Majority.Degree

/-!
# A quotient with the same channel degree bounds

For every accepted subset remove the common factor from exactly `|U| - k`
blocks. This works over rings with zero divisors and keeps all the filtrations
under control for one and the same quotient.
-/

@[expose] public section

namespace Singmaster.Majority

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- Choose the blocks on which a common factor is to be removed. -/
noncomputable def pick (S : Finset ι) (n : ℕ) : Finset ι :=
  (Finset.exists_subset_card_eq (min_le_right n S.card)).choose

omit [DecidableEq ι] in
theorem pick_spec (S : Finset ι) {n : ℕ} (h : n ≤ S.card) :
    pick S n ⊆ S ∧ (pick S n).card = n := by
  have hp := (Finset.exists_subset_card_eq (min_le_right n S.card)).choose_spec
  exact ⟨hp.1, hp.2.trans (min_eq_left h)⟩

/-- `C i` denotes the quotient of `B i` by the block divisor. -/
noncomputable def quotient (U : Finset ι) (k : ℕ) (B C : ι → R) : R :=
  ∑ S ∈ U.powerset with U.card ≤ S.card + k,
    ∏ i ∈ U, if i ∈ pick S (U.card - k) then C i else factor S B i

variable {U : Finset ι} {B C : ι → R}

theorem high_eq_mul_quotient (k : ℕ) {q : R} (h : ∀ i ∈ U, B i = q * C i) :
    high U k B = q ^ (U.card - k) * quotient U k B C := by
  rw [high, quotient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hS
  obtain ⟨hp, hn⟩ := pick_spec S (show U.card - k ≤ S.card by omega)
  have hsub := hp.trans (Finset.mem_powerset.mp hs)
  have he : (∏ i ∈ U, if i ∈ pick S (U.card - k) then q else 1) = q ^ (U.card - k) := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.prod_const, hn]
  rw [← he, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  by_cases hi' : i ∈ pick S (U.card - k)
  · simp [factor, hi', hp hi', h i hi]
  · simp [hi']

theorem high_eq_pow_mul_quotient (k : ℕ) {Q : R} {d : ℕ}
    (h : ∀ i ∈ U, B i = Q ^ d * C i) :
    high U k B = Q ^ ((U.card - k) * d) * quotient U k B C := by
  rw [Nat.mul_comm, pow_mul]
  exact high_eq_mul_quotient k h

namespace Filtration

variable (F : Filtration R) {a : ι → ℕ} {b : ℕ}

theorem quotient_bound (k : ℕ)
    (hB : ∀ i ∈ U, F.bound (a i) (B i))
    (hC : ∀ i ∈ U, F.bound (a i) (C i)) :
    F.bound (∑ i ∈ U, a i) (quotient U k B C) := by
  apply F.sum
  intro S _
  apply F.prod
  intro i hi
  split
  · exact hC i hi
  · exact F.factor_bound S i (hB i hi)

theorem quotient_uniform (k : ℕ)
    (hB : ∀ i ∈ U, F.bound b (B i))
    (hC : ∀ i ∈ U, F.bound b (C i)) :
    F.bound (U.card * b) (quotient U k B C) := by
  simpa using F.quotient_bound (a := fun _ => b) k hB hC

theorem quotient_one_block (j : ι) (k : ℕ)
    (hB : ∀ i ∈ U, F.bound (if i = j then b else 0) (B i))
    (hC : ∀ i ∈ U, F.bound (if i = j then b else 0) (C i)) :
    F.bound b (quotient U k B C) := by
  refine F.mono (F.quotient_bound (a := fun i => if i = j then b else 0) k hB hC) ?_
  rw [Finset.sum_ite_eq']
  split <;> omega

end Filtration
end Singmaster.Majority
