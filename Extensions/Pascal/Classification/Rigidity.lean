module

public import Pascal.Classification.Columns
public import Pascal.MixedDecoder.Classification
public import Pascal.Affine.Parity

/-!
# Identification of the eightfold entries

Of three ordered nontrivial columns, the smallest cannot be interior.
Sparse uniqueness therefore puts the middle one in the interior. Its
pair with the largest column is then determined by rigidity.
-/

@[expose] public section

namespace Singmaster.Classification

open Directions FibFamily

variable {t i : ℕ}

/-- Every additional column preceding the adjacent pair is sparse for
each fixed power, once the entry is large enough. -/
theorem extra_sparse (hr : InteriorRigidity) (C : ℕ) :
    ∃ T : ℕ, ∀ ⦃i n k : ℕ⦄, T ≤ value i → 0 < i → Left (value i) n k →
      k < column i → k^C < n := by
  obtain ⟨T,hT⟩ := hr C
  refine ⟨T,?_⟩
  intro i n k ht hi h hk
  by_contra! hn
  have := (hT ht h (second_left hi) (by omega) hn).2.1
  omega

/-- The extra position, when present, is unique. -/
theorem extra_unique (hr : InteriorRigidity) (hs : Affine.FullSparse) :
    ∃ T : ℕ, ∀ ⦃i n k m j : ℕ⦄, T ≤ value i → 0 < i →
      Left (value i) n k → 2 ≤ k → k < column i →
      Left (value i) m j → 2 ≤ j → j < column i → n = m ∧ k = j := by
  obtain ⟨C,B,hB⟩ := hs
  obtain ⟨A,hA⟩ := extra_sparse hr C
  refine ⟨max A B,?_⟩
  intro i n k m j ht hi hn hk hki hm hj hji
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  have h₁ := hA ha hi hn hki
  have h₂ := hA ha hi hm hji
  rcases lt_trichotomy k j with h | rfl | h
  · exact (hB hb hn hm hk h h₁ h₂).elim
  · exact ⟨hn.unique_row hm,rfl⟩
  · exact (hB hb hm hn hj h h₂ h₁).elim

theorem eventual_triples (hr : InteriorRigidity) (hs : Affine.FullSparse) :
    ∃ T : ℕ, ∀ ⦃t n k m j l r : ℕ⦄, T ≤ t → Left t n k → Left t m j → Left t l r →
      2 ≤ k → k < j → j < r → Adjacent t m j l r := by
  obtain ⟨C,B,hB⟩ := hs
  obtain ⟨A,hA⟩ := hr C
  refine ⟨max A B,?_⟩
  intro t n k m j l r ht hn hm hl hk hkj hjr
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  have h₁ : k^C < n := by
    by_contra! hu
    have := (hA ha hn hl (hkj.trans hjr) hu).2.1
    omega
  exact hA ha hm hl hjr (le_of_not_gt fun h₂ => hB hb hn hm hk hkj h₁ h₂)

theorem eventual_exceptional (hr : InteriorRigidity) (hs : Affine.FullSparse) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (6 < (countedPairs t).ncard ↔ Exceptional t) ∧ ((countedPairs t).ncard = 8 ↔ Exceptional t) := by
  obtain ⟨A,hA⟩ := eventual_triples hr hs
  obtain ⟨B,hB⟩ := Affine.eventual_six_or_eight hs
  refine ⟨max A B,?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  have h : 6 < (countedPairs t).ncard → Exceptional t := by
    intro h₆
    obtain ⟨n,k,m,j,l,r,hn,hm,hl,hk,hkj,hjr⟩ := three_columns h₆
    obtain ⟨_,_,i,⟨hi,_,hj,_,_,he⟩,_⟩ := hA ha hn hm hl hk hkj hjr
    exact ⟨i,hi,he,n,k,he ▸ hn,hk,hkj.trans_eq hj⟩
  exact ⟨⟨h,fun he => (by decide : 6 < 8).trans_le he.eight⟩,
    ⟨fun h₈ => h (by omega),fun he => (hB t hb).resolve_left (by have := he.eight; omega)⟩⟩

theorem eventual_eight_iff (hr : InteriorRigidity) (hs : Affine.FullSparse) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ((countedPairs t).ncard = 8 ↔
      ∃ i : ℕ, 0 < i ∧ t = value i ∧ ∃ n k : ℕ, Left t n k ∧ 2 ≤ k ∧ k < column i) := by
  obtain ⟨T,hT⟩ := eventual_exceptional hr hs
  refine ⟨T,?_⟩
  intro t ht
  rw [(hT t ht).2]
  constructor <;> rintro ⟨i,hi,rfl,he⟩ <;> exact ⟨i,hi,rfl,he⟩

theorem eventual_unique_eight (hr : InteriorRigidity) (hs : Affine.FullSparse) (C : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ((countedPairs t).ncard = 8 ↔
      ∃! i : ℕ, 0 < i ∧ t = value i ∧
        ∃! p : ℕ × ℕ, Left t p.1 p.2 ∧ 2 ≤ p.2 ∧ p.2 < column i ∧ p.2^C < p.1) := by
  obtain ⟨A,hA⟩ := eventual_eight_iff hr hs
  obtain ⟨B,hB⟩ := extra_unique hr hs
  obtain ⟨D,hD⟩ := extra_sparse hr C
  refine ⟨max A (max B D),?_⟩
  intro t ht
  obtain ⟨ha,hbd⟩ := max_le_iff.mp ht
  obtain ⟨hb,hd⟩ := max_le_iff.mp hbd
  rw [hA t ha]
  constructor
  · rintro ⟨i,hi,rfl,n,k,hn,hk,hki⟩
    refine ⟨i,⟨hi,rfl,⟨(n,k),⟨hn,hk,hki,hD hd hi hn hki⟩,?_⟩⟩,?_⟩
    · rintro ⟨m,j⟩ ⟨hm,hj,hji,_⟩
      exact Prod.ext (hB hb hi hm hj hji hn hk hki).1 (hB hb hi hm hj hji hn hk hki).2
    · exact fun j hj => value_mono.injective hj.2.1.symm
  · rintro ⟨i,⟨hi,he,⟨⟨n,k⟩,⟨hn,hk,hki,_⟩,_⟩⟩,_⟩
    exact ⟨i,hi,he,n,k,hn,hk,hki⟩

/-- A later column after the first member of the adjacent pair must be
the second member. This uses rigidity only with exponent two. -/
theorem last_column (hr : InteriorRigidity) :
    ∃ T : ℕ, ∀ ⦃i n k : ℕ⦄, T ≤ value i → 0 < i → Left (value i) n k →
      column i < k → k = column i + 1 := by
  obtain ⟨T,hT⟩ := hr 2
  refine ⟨T,?_⟩
  intro i n k ht hi h hk
  have hu : row i ≤ column i ^ 2 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have he := (next_eq j).2
    have hc := (FibFamily.range hi).2.1
    nlinarith
  exact (hT ht (first_left hi) h hk hu).2.1

theorem six_iff_no_extra (hr : InteriorRigidity) :
    ∃ T : ℕ, ∀ ⦃i : ℕ⦄, T ≤ value i → 0 < i →
      ((countedPairs (value i)).ncard = 6 ↔ ¬ Extra i) := by
  obtain ⟨T,hT⟩ := last_column hr
  refine ⟨T,?_⟩
  intro i ht hi
  constructor
  · intro h he
    have := eight_of_extra hi he
    omega
  intro he
  have hu := Positions.of_columns (t := value i) {1,column i,column i+1} (by
    intro n k h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have hk := h.1.1
    by_cases h₁ : k = 1
    · exact .inl h₁
    right
    rcases lt_trichotomy k (column i) with hki | hki | hki
    · exact (he ⟨n,k,h,by omega,hki⟩).elim
    · exact .inl hki
    · exact .inr (hT ht hi h hki))
  exact le_antisymm (hu.trans (Nat.mul_le_mul_left 2 Finset.card_le_three)) (multiplicity hi).2

theorem eventual_fibonacci (hs : Affine.FullSparse) :
    ∃ I : ℕ, ∀ i : ℕ, I ≤ i →
      (countedPairs (value i)).ncard = 6 ∨ (countedPairs (value i)).ncard = 8 := by
  obtain ⟨T,hT⟩ := Affine.eventual_six_or_eight hs
  refine ⟨T+1,?_⟩
  intro i hi
  have ht : T ≤ value i := (show T ≤ i by omega).trans (value_mono.id_le i)
  have hl := (multiplicity (show 0 < i by omega)).2
  have hu := hT _ ht
  omega

theorem eventual_fibonacci_iff (hr : InteriorRigidity) (hs : Affine.FullSparse) :
    ∃ I : ℕ, ∀ i : ℕ, I ≤ i →
      ((countedPairs (value i)).ncard = 8 ↔ Extra i) ∧
      ((countedPairs (value i)).ncard = 6 ↔ ¬ Extra i) := by
  obtain ⟨T,hT⟩ := six_iff_no_extra hr
  obtain ⟨J,hJ⟩ := eventual_fibonacci hs
  refine ⟨max (T+1) J,?_⟩
  intro i hi
  have ht : T ≤ value i := (show T ≤ i by omega).trans (value_mono.id_le i)
  have h₆ := hT ht (by omega)
  have hu := hJ i (by omega)
  refine ⟨?_,h₆⟩
  rw [← not_iff_not,← h₆]
  omega

end Singmaster.Classification
