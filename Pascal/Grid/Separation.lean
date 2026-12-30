module

public import Pascal.Grid.CommonFactor

/-!
# Excluding common factors away from the exceptional lines

The quantitative finite theorem needs only the larger grid size to exceed
a threshold. The sequential theorem also covers a fixed smaller grid.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Grid

open Finset
open Singmaster.Affine (Poly)

section Finite

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

/-- The finite contrapositive supplies the exclusion hypothesis when
constructing representatives modulo translated ideals. -/
theorem no_common_factor
    {B M₁ M₂ m n N : ℕ} {f : Poly K}
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B * M₁) (hf₂ : f.degreeOf 1 ≤ B * M₂)
    (hB : 0 < B) (hM : M₁ ≤ M₂) (hlarge : 250000 * B ≤ M₂) (hm : M₂ ≤ 2 * m)
    (hp : lineThreshold B M₁ M₂ n N < p)
    (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hfar : ¬ ∃ w, NearLine (2000 * B) m n N w)
    {q : Poly K} (hq : Irreducible q) (hd : ∀ z ∈ shiftBox M₁ M₂, q ∣ translate z f)
    {i j : ℕ} (hi : i < M₁) (hj : j < M₂)
    (hz : atPoint (i : K) (j : K) q = 0)
    {u v : ℕ} (hu : u ≤ M₁) (hv : v ≤ M₂) :
    atPoint ((n + u : ℕ) : K) ((N + v : ℕ) : K) q ≠ 0 := by
  intro ht
  exact hfar (nearLine_of_common_factor hf hf₁ hf₂ hB hM hlarge hm hp
    hn hN hi hj hu hv hq hd hz ht)

end Finite

/-- A failure of the fixed-line conclusion is eventually uniform over all
coefficient pairs with a prescribed bound. -/
theorem eventually_far {m n N : ℕ → ℕ}
    (h : ¬ ∃ C w, ∀ I : ℕ, ∃ i ≥ I, NearLine C (m i) (n i) (N i) w)
    (C : ℕ) : ∃ I : ℕ, ∀ i ≥ I, ¬ ∃ w, NearLine C (m i) (n i) (N i) w := by
  classical
  have hlast (w : ℕ × ℕ) :
      ∃ I : ℕ, ∀ i ≥ I, ¬ NearLine C (m i) (n i) (N i) w := by
    have hw : ¬ ∀ I : ℕ, ∃ i ≥ I, NearLine C (m i) (n i) (N i) w :=
      fun hw => h ⟨C, w, hw⟩
    obtain ⟨I,hI⟩ := not_forall.mp hw
    exact ⟨I, fun i hi he => hI ⟨i,hi,he⟩⟩
  obtain ⟨last,hlast⟩ := Classical.skolem.mp hlast
  let S := range (C+1) ×ˢ range (C+1)
  refine ⟨S.sup last, ?_⟩
  rintro i hi ⟨w,hw⟩
  have hwS : w ∈ S := mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hw.2.1),
    mem_range.mpr (Nat.lt_succ_of_le hw.2.2.2.1)⟩
  exact hlast w i ((Finset.le_sup hwS).trans hi) hw

/-- For each fixed degree bound, first choose an index threshold. The
characteristic threshold thereafter depends only on the rows and side lengths. -/
theorem eventually_no_common_factor
    {M₁ M₂ m n N : ℕ → ℕ} {B : ℕ} (hB : 0 < B)
    (hgrow : ∀ A : ℕ, ∃ I : ℕ, ∀ i ≥ I, A ≤ M₂ i)
    (hfar : ¬ ∃ C w, ∀ I : ℕ, ∃ i ≥ I, NearLine C (m i) (n i) (N i) w) :
    ∃ I : ℕ, ∀ k ≥ I, M₁ k ≤ M₂ k → M₂ k ≤ 2 * m k → M₁ k ≤ n k → M₂ k ≤ N k →
      ∀ {p : ℕ}, lineThreshold B (M₁ k) (M₂ k) (n k) (N k) < p →
      ∀ {K : Type*} [Field K] [CharP K p] {f q : Poly K},
      f ≠ 0 → f.degreeOf 0 ≤ B * M₁ k → f.degreeOf 1 ≤ B * M₂ k →
      Irreducible q → (∀ z ∈ shiftBox (M₁ k) (M₂ k), q ∣ translate z f) →
      ∀ {i j : ℕ}, i < M₁ k → j < M₂ k → atPoint (i : K) (j : K) q = 0 →
      ∀ {u v : ℕ}, u ≤ M₁ k → v ≤ M₂ k →
      atPoint ((n k + u : ℕ) : K) ((N k + v : ℕ) : K) q ≠ 0 := by
  obtain ⟨I,hI⟩ := hgrow (250000 * B)
  obtain ⟨J,hJ⟩ := eventually_far hfar (2000 * B)
  refine ⟨max I J, ?_⟩
  intro k hk hM hm hn hN p hp K _ _ f q hf hf₁ hf₂ hq hd i j hi hj hz u v hu hv
  exact no_common_factor hf hf₁ hf₂ hB hM (hI k (by omega)) hm hp hn hN
    (hJ k (by omega)) hq hd hi hj hz hu hv

end Singmaster.Grid
