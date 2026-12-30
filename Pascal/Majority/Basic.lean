module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.RingEquiv
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Divisibility.Basic

/-!
# A polynomial majority test with a truncated expansion

A subset of blocks is accepted if its complement has size at most `k`.
The low expression retains at most `k` differences in each product expansion.
All identities are valid in arbitrary commutative rings, including jet rings.
-/

@[expose] public section

namespace Singmaster.Majority

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

variable {U S bad : Finset ι} {A B : ι → R} {k : ℕ}

/-- In a block in `S` use the supplied value. Other blocks contribute its complement. -/
def factor (S : Finset ι) (X : ι → R) (i : ι) : R :=
  if i ∈ S then X i else 1 - X i

/-- One summand of the expansion of a product of sums. -/
def term (U I : Finset ι) (X Y : ι → R) : R :=
  (∏ i ∈ I, X i) * ∏ i ∈ U \ I, Y i

/-- Expand each `Y i` as `(Y i - X i) + X i` and use at most `k` differences. -/
def trunc (U : Finset ι) (k : ℕ) (X Y : ι → R) : R :=
  ∑ I ∈ U.powerset with I.card ≤ k, term U I (Y - X) X

/-- The threshold polynomial on the upper representatives. -/
def high (U : Finset ι) (k : ℕ) (B : ι → R) : R :=
  ∑ S ∈ U.powerset with U.card ≤ S.card + k, ∏ i ∈ U, factor S B i

/-- Its expansion around the lower representatives through `k` differences. -/
def low (U : Finset ι) (k : ℕ) (A B : ι → R) : R :=
  ∑ S ∈ U.powerset with U.card ≤ S.card + k, trunc U k (factor S A) (factor S B)

theorem prod_factor (hs : S ⊆ U) (B : ι → R) :
    (∏ i ∈ U, factor S B i) = term U S B (1 - B) := by
  rw [← Finset.prod_sdiff hs, mul_comm, term]
  congr 1
  · exact Finset.prod_congr rfl fun _ hi => ite_eq_left hi
  · exact Finset.prod_congr rfl fun _ hi => ite_eq_right (Finset.mem_sdiff.mp hi).2

theorem trunc_eq (hk : bad.card ≤ k) (h : ∀ i ∈ U, i ∉ bad → A i = B i) :
    trunc U k A B = ∏ i ∈ U, B i := by
  calc
    _ = ∑ I ∈ U.powerset, term U I (B - A) A := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hI hn
      have hns : ¬I ⊆ bad := fun hs =>
        hn (Finset.mem_filter.mpr ⟨hI, (Finset.card_le_card hs).trans hk⟩)
      obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hns
      have hzero : (B - A) i = 0 := sub_eq_zero.mpr (h i (Finset.mem_powerset.mp hI hi) hi').symm
      rw [term, Finset.prod_eq_zero hi hzero, zero_mul]
    _ = _ := by
      simp only [term, ← Finset.prod_add, Pi.sub_apply, sub_add_cancel]

/-- Agreement in all but `k` blocks makes the truncation exact. -/
theorem low_eq_high (hk : bad.card ≤ k) (h : ∀ i ∈ U, i ∉ bad → A i = B i) :
    low U k A B = high U k B := by
  refine Finset.sum_congr rfl fun S _ => trunc_eq hk ?_
  intro i hi hi'
  simp only [factor, h i hi hi']

theorem full_sum (U : Finset ι) (B : ι → R) :
    (∑ S ∈ U.powerset, ∏ i ∈ U, factor S B i) = 1 := by
  calc
    _ = ∑ S ∈ U.powerset, term U S B (1 - B) :=
      Finset.sum_congr rfl fun S hS => prod_factor (Finset.mem_powerset.mp hS) B
    _ = _ := by
      simp only [term, ← Finset.prod_add, Pi.sub_apply, Pi.one_apply, add_sub_cancel,
        Finset.prod_const_one]

/-- The threshold polynomial is one even if `k` entries are arbitrary. -/
theorem high_eq_one (hk : bad.card ≤ k) (h : ∀ i ∈ U, i ∉ bad → B i = 1) :
    high U k B = 1 := by
  refine Eq.trans ?_ (full_sum U B)
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro S hS hn
  have hns : ¬U \ S ⊆ bad := by
    intro hs
    have hcard := (Finset.card_le_card hs).trans hk
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)] at hcard
    exact hn (Finset.mem_filter.mpr ⟨hS, by omega⟩)
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hns
  obtain ⟨hiU, hiS⟩ := Finset.mem_sdiff.mp hi
  exact Finset.prod_eq_zero hiU (by simp [factor, hiS, h i hiU hi'])

/-- A strict majority of zero entries forces zero. -/
theorem high_eq_zero (hk : bad.card ≤ k) (hsize : 2 * k < U.card)
    (h : ∀ i ∈ U, i ∉ bad → B i = 0) : high U k B = 0 := by
  apply Finset.sum_eq_zero
  intro S hS
  obtain ⟨hS, hcard⟩ := Finset.mem_filter.mp hS
  have hns : ¬S ⊆ bad := by
    intro hs
    have := (Finset.card_le_card hs).trans hk
    omega
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hns
  have hiU := Finset.mem_powerset.mp hS hi
  exact Finset.prod_eq_zero hiU (by simp [factor, hi, h i hiU hi'])

/-- The common power contributed by the accepted blocks survives summation. -/
theorem pow_dvd_high {Q : R} {d : ℕ} (k : ℕ) (h : ∀ i ∈ U, Q ^ d ∣ B i) :
    Q ^ ((U.card - k) * d) ∣ high U k B := by
  apply Finset.dvd_sum
  intro S hS
  obtain ⟨hS, hcard⟩ := Finset.mem_filter.mp hS
  have hs := Finset.mem_powerset.mp hS
  rw [prod_factor hs, term, Nat.mul_comm, pow_mul]
  apply dvd_mul_of_dvd_left
  apply (pow_dvd_pow (Q ^ d) (show U.card - k ≤ S.card by omega)).trans
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi => h i (hs hi)

section Evaluation

variable {T : Type*} [CommRing T] (φ : R →+* T)

theorem map_factor (S : Finset ι) (X : ι → R) (i : ι) :
    φ (factor S X i) = factor S (φ ∘ X) i := by
  unfold factor
  split <;> simp

theorem map_trunc (U : Finset ι) (k : ℕ) (X Y : ι → R) :
    φ (trunc U k X Y) = trunc U k (φ ∘ X) (φ ∘ Y) := by
  simp only [trunc, map_sum, term, map_mul, map_prod, Pi.sub_apply, map_sub, Function.comp_apply]

theorem map_high (U : Finset ι) (k : ℕ) (B : ι → R) :
    φ (high U k B) = high U k (φ ∘ B) := by
  simp only [high, map_sum, map_prod, map_factor]

theorem map_low (U : Finset ι) (k : ℕ) (A B : ι → R) :
    φ (low U k A B) = low U k (φ ∘ A) (φ ∘ B) := by
  have h (S : Finset ι) (X : ι → R) : φ ∘ factor S X = factor S (φ ∘ X) :=
    funext (map_factor φ S X)
  simp only [low, map_sum, map_trunc, h]

/-- Evaluation in a helper jet ring can leave all bad blocks unrestricted. -/
theorem map_low_eq_high (hk : bad.card ≤ k)
    (h : ∀ i ∈ U, i ∉ bad → φ (A i) = φ (B i)) :
    φ (low U k A B) = φ (high U k B) := by
  rw [map_low, map_high]
  exact low_eq_high hk h

/-- At the selected target the good blocks are normalized to one. -/
theorem map_high_eq_one (hk : bad.card ≤ k)
    (h : ∀ i ∈ U, i ∉ bad → φ (B i) = 1) : φ (high U k B) = 1 := by
  rw [map_high]
  exact high_eq_one hk h

/-- At a different target the good blocks vanish. -/
theorem map_high_eq_zero (hk : bad.card ≤ k) (hsize : 2 * k < U.card)
    (h : ∀ i ∈ U, i ∉ bad → φ (B i) = 0) : φ (high U k B) = 0 := by
  rw [map_high]
  exact high_eq_zero hk hsize h

end Evaluation

end Singmaster.Majority
