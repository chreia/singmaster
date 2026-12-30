module

public import Pascal.Grid.Transfer

/-!
# Uniformity over the target widths and characteristic

A counterexample sequence to the fixed-line conclusion admits one index
threshold for all window choices and all thickening exponents. Once an
index is fixed, one characteristic threshold works for all these choices.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Grid

open Singmaster.Affine (Poly)
open Singmaster.Products (extra_le)

/-- Enlarging either width increases the explicit threshold weakly. -/
theorem transferThreshold_mono {B M₁ M₂ M₁' M₂' n N : ℕ}
    (hx : M₁ ≤ M₁') (hy : M₂ ≤ M₂') :
    transferThreshold B M₁ M₂ n N ≤ transferThreshold B M₁' M₂' n N := by
  have h₁ := Nat.mul_le_mul_left B hx
  have h₂ := Nat.mul_le_mul_left B hy
  unfold transferThreshold lineThreshold
  apply max_le_max
  · exact max_le_max (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy)
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left hx _))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hy _)))
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂)
      (Nat.mul_le_mul_left _ h₁)) (Nat.mul_le_mul_left _ h₂)

variable {t k m n N : ℕ → ℕ} {B : ℕ}

/-- The sequence version of the bivariate transfer identity, with
all target shifts allowed up to the original lower indices. -/
theorem eventually_transfer_window
    (hB : 0 < B) (hg : ∀ A : ℕ, ∃ I : ℕ, ∀ i ≥ I, A ≤ m i)
    (hpair : ∀ i, Left (t i) (n i) (k i) ∧ Left (t i) (N i) (m i))
    (hfar : ¬ ∃ C w, ∀ I : ℕ, ∃ i ≥ I, NearLine C (m i) (n i) (N i) w) :
    ∃ I : ℕ, ∀ i ≥ I,
      ∀ {p : ℕ}, transferThreshold B (2*k i) (2*m i) (n i) (N i) < p →
      ∀ {a b : ℕ}, a ≤ k i → b ≤ m i → k i+a ≤ m i+b →
      ∀ {K : Type*} [Field K] [Fintype K] [CharP K p] {f : Poly K},
      f ≠ 0 → f.degreeOf 0 ≤ B*(k i+a) → f.degreeOf 1 ≤ B*(m i+b) →
      ∀ d : ℕ, Nonempty (Transfer B (k i+a) (m i+b) d Finset.univ
        (windowPoint K (n i) (N i) a b) f) := by
  obtain ⟨I,hI⟩ := hg (250000*B)
  obtain ⟨J,hJ⟩ := eventually_far hfar (2000*B)
  refine ⟨max I J, ?_⟩
  intro i hi p hp a b ha hb hM K _ _ _ f hf hf₁ hf₂ d
  obtain ⟨h,H⟩ := hpair i
  exact transfer_window h.1.1 H.1.1 ha hb h.2 H.2 hf hf₁ hf₂ hB hM
    ((hI i (by omega)).trans (Nat.le_add_right _ _))
    ((transferThreshold_mono (by omega) (by omega)).trans_lt hp) (hJ i (by omega)) d

/-- Under the sparse sequence hypotheses it is enough that the smaller
lower index tends to infinity. The conclusions hold for every floor ratio. -/
theorem eventually_transfer_floorTargets
    (hB : 0 < B) (hg : ∀ A : ℕ, ∃ I : ℕ, ∀ i ≥ I, A ≤ k i)
    (hkm : ∀ i, k i < m i)
    (hpair : ∀ i, Left (t i) (n i) (k i) ∧ Left (t i) (N i) (m i))
    (hfar : ¬ ∃ C w, ∀ I : ℕ, ∃ i ≥ I, NearLine C (m i) (n i) (N i) w) :
    ∃ I : ℕ, ∀ i ≥ I,
      ∀ {p : ℕ}, transferThreshold B (2*k i) (2*m i) (n i) (N i) < p →
      ∀ {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R] [FloorSemiring R]
        {δ : R}, 0 ≤ δ → δ ≤ 1 →
      let a := ⌊δ * k i⌋₊
      let b := ⌊δ * m i⌋₊
      ∀ {K : Type*} [Field K] [Fintype K] [CharP K p] {f : Poly K},
      f ≠ 0 → f.degreeOf 0 ≤ B*(k i+a) → f.degreeOf 1 ≤ B*(m i+b) →
      ∀ d : ℕ, Nonempty (Transfer B (k i+a) (m i+b) d Finset.univ
        (windowPoint K (n i) (N i) a b) f) := by
  have hg' : ∀ A : ℕ, ∃ I : ℕ, ∀ i ≥ I, A ≤ m i := by
    intro A
    obtain ⟨I,hI⟩ := hg A
    exact ⟨I, fun i hi => (hI i hi).trans (hkm i).le⟩
  obtain ⟨I,hI⟩ := eventually_transfer_window hB hg' hpair hfar
  refine ⟨I, ?_⟩
  intro i hi p hp R _ _ _ _ δ hδ₀ hδ
  have hab : ⌊δ * k i⌋₊ ≤ ⌊δ * m i⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hkm i).le) hδ₀)
  intro a b K _ _ _ f hf hf₁ hf₂ d
  exact hI i hi hp (extra_le hδ _) (extra_le hδ _) (Nat.add_le_add (hkm i).le hab)
    hf hf₁ hf₂ d

end Singmaster.Grid
