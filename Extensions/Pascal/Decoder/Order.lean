module

public import Pascal.Decoder.Expansion
public import Pascal.Majority.Weight
public import Pascal.Contact.Jets

/-!
# Lower and upper bounds on monomial weights

The cut defining a product of jet spaces can test several weights at once.
A monomial is discarded as soon as it fails one of the tests.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Majority MvPolynomial

variable {K R σ : Type*} [CommRing K] [CommRing R]

theorem index_add (θ : σ → ℕ) (i j : σ →₀ ℕ) :
    indexWeight θ (i + j) = indexWeight θ i + indexWeight θ j := by
  exact Finsupp.sum_add_index' (by simp) (fun _ _ _ => Nat.mul_add _ _ _)

theorem index_single (θ : σ → ℕ) (s : σ) (e : ℕ) :
    indexWeight θ (Finsupp.single s e) = θ s * e := Finsupp.sum_single_index (by simp)

theorem index_pos {θ : σ → ℕ} (hθ : ∀ s, 0 < θ s) {i : σ →₀ ℕ} (hi : i ≠ 0) :
    0 < indexWeight θ i := by
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hi
  exact lt_of_lt_of_le (Nat.mul_pos (hθ s) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)))
    (Finset.single_le_sum (f := fun s => θ s * i s) (fun _ _ => Nat.zero_le _) hs)

theorem weighted_C (θ : σ → ℕ) (a : K) : Weighted θ 0 (C a) := by
  intro i hi
  have he : i = 0 := Finset.mem_singleton.mp
    (support_monomial_subset (s := 0) (a := a) hi)
  simp [he]

theorem weighted_X (K : Type*) [CommRing K] (θ : σ → ℕ) (s : σ) :
    Weighted θ (θ s) (X s : MvPolynomial σ K) := by
  intro i hi
  have he : i = Finsupp.single s 1 := Finset.mem_singleton.mp
    (support_monomial_subset (s := Finsupp.single s 1) (a := (1 : K)) hi)
  change indexWeight θ i ≤ _
  rw [he, index_single, mul_one]

/-- Any homomorphism with controlled images on variables and constants
preserves the corresponding weight bound. -/
theorem weighted_map {θ : σ → ℕ} {f : MvPolynomial σ K} {a : ℕ}
    (h : Weighted θ a f) (F : Filtration R) (φ : MvPolynomial σ K →+* R)
    (hC : ∀ z, F.bound 0 (φ (C z))) (hX : ∀ s, F.bound (θ s) (φ (X s))) :
    F.bound a (φ f) := by
  rw [← support_sum_monomial_coeff f, map_sum]
  refine F.sum fun i hi => ?_
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hv : ∀ s ∈ i.support, F.bound (θ s * i s) (φ (X s ^ i s)) := by
    intro s _
    rw [map_pow, Nat.mul_comm]
    exact F.power (hX s) _
  exact F.mono (F.times (hC _) (F.prod hv)) (by rw [zero_add]; exact h i hi)

/-- A monomial ideal given by an upward closed set of discarded exponents. -/
def discard (K : Type*) [CommRing K] (P : (σ →₀ ℕ) → Prop)
    (h : ∀ i j, P j → P (i + j)) : Ideal (MvPolynomial σ K) where
  carrier := {f | ∀ i ∈ f.support, P i}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro f g hf hg i hi
    exact (Finset.mem_union.mp (support_add hi)).elim (hf i) (hg i)
  smul_mem' := by
    classical
    intro f g hg i hi
    obtain ⟨j, _, l, hl, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
    exact h j l (hg l hl)

/-- The ideal of terms of order at least d, measured using weights θ. -/
def orderIdeal (K : Type*) [CommRing K] (θ : σ → ℕ) (d : ℕ) :
    Ideal (MvPolynomial σ K) :=
  discard K (fun i => d ≤ indexWeight θ i) fun i j hj => by
    rw [index_add]
    exact hj.trans (Nat.le_add_left _ _)

namespace orderIdeal

variable {θ : σ → ℕ} {a b : ℕ} {f g : MvPolynomial σ K}

theorem mem : f ∈ orderIdeal K θ a ↔ ∀ i ∈ f.support, a ≤ indexWeight θ i := Iff.rfl

theorem antitone (h : a ≤ b) : orderIdeal K θ b ≤ orderIdeal K θ a :=
  fun _ hf i hi => h.trans (hf i hi)

theorem mul : orderIdeal K θ a * orderIdeal K θ b ≤ orderIdeal K θ (a + b) := by
  classical
  refine Ideal.mul_le.mpr fun f hf g hg i hi => ?_
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  rw [index_add]
  exact Nat.add_le_add (hf j hj) (hg k hk)

theorem power (θ : σ → ℕ) (a r : ℕ) : (orderIdeal K θ a) ^ r ≤ orderIdeal K θ (r * a) := by
  induction r with
  | zero => exact fun _ _ _ _ => by rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact Ideal.mul_le.mpr fun _ hf _ hg => mul (Ideal.mul_mem_mul (ih hf) hg)

theorem mem_X (K : Type*) [CommRing K] (θ : σ → ℕ) (s : σ) :
    (X s : MvPolynomial σ K) ∈ orderIdeal K θ (θ s) := by
  intro i hi
  have he : i = Finsupp.single s 1 := Finset.mem_singleton.mp
    (support_monomial_subset (s := Finsupp.single s 1) (a := (1 : K)) hi)
  rw [he, index_single, mul_one]

theorem mem_one (hθ : ∀ s, 0 < θ s) (h : constantCoeff f = 0) :
    f ∈ orderIdeal K θ 1 := by
  intro i hi
  exact index_pos hθ (fun he => by subst i; exact mem_support_iff.mp hi h)

/-- Truncation can be chosen with no terms of weight larger than the budget. -/
theorem truncate (θ : σ → ℕ) (d : ℕ) (f : MvPolynomial σ K) :
    ∃ g, Weighted θ d g ∧ f - g ∈ orderIdeal K θ (d + 1) := by
  classical
  let P (i : σ →₀ ℕ) := indexWeight θ i ≤ d
  let v (i : σ →₀ ℕ) := monomial i (f.coeff i)
  refine ⟨∑ i ∈ f.support with P i, v i, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.mp (support_sum hj)
    have he : j = i := Finset.mem_singleton.mp (support_monomial_subset hj)
    exact he.symm ▸ (Finset.mem_filter.mp hi).2
  · have h : f = ∑ i ∈ f.support, v i := (support_sum_monomial_coeff f).symm
    conv => pattern f - _; lhs; rw [h]
    rw [← Finset.sum_filter_add_sum_filter_not f.support P v, add_sub_cancel_left]
    intro j hj
    obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.mp (support_sum hj)
    have he : j = i := Finset.mem_singleton.mp (support_monomial_subset hj)
    rw [he]
    exact Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2

end orderIdeal
end Singmaster.Decoder
