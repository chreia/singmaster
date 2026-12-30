module

public import Columns.Singleton

/-!
# Eventual bounds and the remaining finite-column questions

The first reduction assumes finiteness for each pair of fixed lower
indices. The second allows the larger lower index to vary in the
sparse region. Neither assumption enters sparse uniqueness.
-/

@[expose] public section

namespace Singmaster.Affine

open Finset

/-- Finiteness for each fixed pair of nontrivial columns. -/
def FixedPairs : Prop :=
  ∀ k m : ℕ, 2 ≤ k → k < m →
    {t : ℕ | ∃ n N : ℕ, Left t n k ∧ Left t N m}.Finite

/-- A fixed column and a variable sparse column give only finitely many values,
with a suitable power threshold depending on the fixed column. -/
def FixedSparse : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ C : ℕ,
    {t : ℕ | ∃ n N m : ℕ, Left t n k ∧ Left t N m ∧ k < m ∧ m^C < N}.Finite

private theorem low_bound (hf : FixedPairs) (D : ℕ) :
    ∃ B : ℕ, ∀ t : ℕ, B ≤ t →
      ((leftPairs t).filter fun p => 2 ≤ p.2 ∧ p.2 < D).card ≤ 1 := by
  have hx (i : Fin D × Fin D) :
      ∃ B : ℕ, ∀ t n N : ℕ, B ≤ t → 2 ≤ i.1.val → i.1.val < i.2.val →
        Left t n i.1.val → Left t N i.2.val → False := by
    by_cases h : 2 ≤ i.1.val ∧ i.1.val < i.2.val
    · obtain ⟨b,hb⟩ := (hf _ _ h.1 h.2).bddAbove
      refine ⟨b+1,?_⟩
      intro t n N ht _ _ x y
      exact (Nat.not_succ_le_self b) (ht.trans (hb (show t ∈ _ from ⟨n,N,x,y⟩)))
    exact ⟨0,fun _ _ _ _ h₁ h₂ _ _ => h ⟨h₁,h₂⟩⟩
  choose B hB using hx
  refine ⟨∑ i, B i,?_⟩
  intro t ht
  have hu {n N k m : ℕ} (x : Left t n k) (y : Left t N m)
      (hk : 2 ≤ k) (hm : m < D) (h : k < m) : False := by
    let i : Fin D × Fin D := (⟨k,h.trans hm⟩,⟨m,hm⟩)
    have hi : B i ≤ ∑ j, B j := single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact hB i t n N (hi.trans ht) hk h x y
  apply card_le_one.mpr
  rintro ⟨n,k⟩ hx ⟨N,m⟩ hy
  obtain ⟨hx,hk,hkd⟩ := mem_filter.mp hx
  obtain ⟨hy,hm,hmd⟩ := mem_filter.mp hy
  have x := mem_leftPairs.mp hx
  have y := mem_leftPairs.mp hy
  rcases lt_trichotomy k m with h | h | h
  · exact (hu x y hk hmd h).elim
  · subst m
    exact Prod.ext (x.unique_row y) rfl
  · exact (hu y x hm hkd h).elim

private theorem omit_first (t : ℕ) :
    (leftPairs t).card ≤ 1 + ((leftPairs t).filter fun p => 2 ≤ p.2).card := by
  let L := (leftPairs t).filter fun p => p.2 = 1
  have hL : L.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨n,k⟩ hx ⟨N,m⟩ hy
    obtain ⟨hx,hk⟩ := mem_filter.mp hx
    obtain ⟨hy,hm⟩ := mem_filter.mp hy
    change k = 1 at hk
    change m = 1 at hm
    subst k m
    exact Prod.ext ((mem_leftPairs.mp hx).unique_row (mem_leftPairs.mp hy)) rfl
  have hs : leftPairs t ⊆ L ∪ (leftPairs t).filter fun p => 2 ≤ p.2 := by
    rintro ⟨n,k⟩ h
    have hp := (mem_leftPairs.mp h).1.1
    rcases eq_or_ne k 1 with he | he
    · exact mem_union_left _ (mem_filter.mpr ⟨h,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,show 2 ≤ k by omega⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right hL _))

theorem eventual_ten (hi : InteriorBound) (hs : SparseLines) (hf : FixedPairs) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → (countedPairs t).ncard ≤ 10 := by
  obtain ⟨D,B,hB⟩ := three_large hi hs
  obtain ⟨A,hA⟩ := low_bound hf D
  refine ⟨max A B,?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  have hsub : (leftPairs t).filter (fun p => 2 ≤ p.2) ⊆
      (leftPairs t).filter (fun p => 2 ≤ p.2 ∧ p.2 < D) ∪
        (leftPairs t).filter (fun p => D ≤ p.2) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hp
    rcases lt_or_ge p.2 D with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hy,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have hsmall := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (hA t ha) (hB t hb)))
  exact (solutions_ncard_le t).trans
    (Nat.mul_le_mul_left 2 ((omit_first t).trans (Nat.add_le_add_left hsmall 1)))


/-- Sparse uniqueness down to the second column. -/
def FullSparse : Prop :=
  ∃ C B : ℕ, ∀ ⦃t n N k m : ℕ⦄, B ≤ t →
    Left t n k → Left t N m → 2 ≤ k → k < m → k^C < n → m^C < N → False

theorem fixed_of_full (h : FullSparse) : FixedSparse := by
  obtain ⟨C,B,h⟩ := h
  intro k hk
  refine ⟨C,(finite_toSet (range (B + (k^C)^k + 1))).subset ?_⟩
  rintro t ⟨n,N,m,x,y,hkm,hN⟩
  apply mem_range.mpr
  rcases lt_or_ge t B with ht | ht
  · omega
  rcases le_or_gt n (k^C) with hn | hn
  · have hs := (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_left hn k)
    rw [x.1.2.2] at hs
    omega
  exact (h ht x y hk hkm hn hN).elim

theorem full_of_fixed (hs : SparseLines) (hf : FixedSparse) : FullSparse := by
  obtain ⟨D,hD⟩ := unique_sparse hs
  have hx (i : Fin D) :
      ∃ C B : ℕ, ∀ ⦃t n N m : ℕ⦄, B ≤ t → 2 ≤ i.val → i.val < m →
        Left t n i.val → Left t N m → m^C < N → False := by
    by_cases h : 2 ≤ i.val
    · obtain ⟨C,hC⟩ := hf i.val h
      obtain ⟨b,hb⟩ := hC.bddAbove
      refine ⟨C,b+1,?_⟩
      intro t n N m ht _ h x y hN
      exact (Nat.not_succ_le_self b) (ht.trans (hb (show t ∈ _ from ⟨n,N,m,x,y,h,hN⟩)))
    exact ⟨0,0,by intro _ _ _ _ _ hi; exact (h hi).elim⟩
  choose C B hB using hx
  refine ⟨D + ∑ i, C i, ∑ i, B i,?_⟩
  intro t n N k m ht x y hk hkm hn hN
  rcases lt_or_ge k D with h | h
  · let i : Fin D := ⟨k,h⟩
    have hc : C i ≤ ∑ j, C j := single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hb : B i ≤ ∑ j, B j := single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact hB i (hb.trans ht) hk hkm x y
      ((Nat.pow_le_pow_right y.1.1 (hc.trans (Nat.le_add_left _ _))).trans_lt hN)
  have hx : (n,k) ∈ sparsePairs t D := mem_sparsePairs.mpr
    ⟨x,h,(Nat.pow_le_pow_right x.1.1 (Nat.le_add_right _ _)).trans_lt hn⟩
  have hy : (N,m) ∈ sparsePairs t D := mem_sparsePairs.mpr
    ⟨y,h.trans hkm.le,(Nat.pow_le_pow_right y.1.1 (Nat.le_add_right _ _)).trans_lt hN⟩
  exact hkm.ne (congrArg Prod.snd (card_le_one.mp (hD t) _ hx _ hy))

theorem full_iff_fixed (hs : SparseLines) : FullSparse ↔ FixedSparse :=
  ⟨fixed_of_full,full_of_fixed hs⟩

theorem eventual_eight_of_full (hi : InteriorBound) (hs : FullSparse) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → (countedPairs t).ncard ≤ 8 := by
  obtain ⟨C,B,hB⟩ := hs
  obtain ⟨A,hA⟩ := hi C
  refine ⟨max A B,?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  let X := (leftPairs t).filter fun p => 2 ≤ p.2 ∧ p.2^C < p.1
  have hX : X.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨n,k⟩ hx ⟨N,m⟩ hy
    obtain ⟨hx,hk,hn⟩ := mem_filter.mp hx
    obtain ⟨hy,hm,hN⟩ := mem_filter.mp hy
    have x := mem_leftPairs.mp hx
    have y := mem_leftPairs.mp hy
    rcases lt_trichotomy k m with h | h | h
    · exact (hB hb x y hk h hn hN).elim
    · subst m
      exact Prod.ext (x.unique_row y) rfl
    · exact (hB hb y x hm h hN hn).elim
  have hsub : (leftPairs t).filter (fun p => 2 ≤ p.2) ⊆
      (leftPairs t).filter (fun p => p.1 ≤ p.2^C) ∪ X := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_filter.mp hp
    rcases le_or_gt p.1 (p.2^C) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,hy,h⟩)
  have hsmall := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (hA t ha) hX))
  exact (solutions_ncard_le t).trans
    (Nat.mul_le_mul_left 2 ((omit_first t).trans (Nat.add_le_add_left hsmall 1)))

theorem eventual_eight (hi : InteriorBound) (hs : SparseLines) (hf : FixedSparse) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → (countedPairs t).ncard ≤ 8 :=
  eventual_eight_of_full hi (full_of_fixed hs hf)


/-- The mixed case with the second lower index sufficiently large. -/
def FixedWide : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ M C : ℕ, ∀ ⦃t n N m : ℕ⦄,
    Left t n k → Left t N m → k < m → M ≤ m → m^C < N → False

theorem fixed_split : FixedSparse ↔ FixedPairs ∧ FixedWide := by
  constructor
  · intro hf
    constructor
    · intro k m hk hkm
      obtain ⟨C,hC⟩ := hf k hk
      let L := range ((m^C)^m+1)
      refine (hC.union (finite_toSet L)).subset ?_
      rintro t ⟨n,N,x,y⟩
      rcases le_or_gt N (m^C) with h | h
      · have hh := (Nat.choose_le_pow N m).trans (Nat.pow_le_pow_left h m)
        rw [y.1.2.2] at hh
        exact Or.inr (mem_range.mpr (Nat.lt_succ_of_le hh))
      exact Or.inl ⟨n,N,m,x,y,hkm,h⟩
    intro k hk
    obtain ⟨C,hC⟩ := hf k hk
    obtain ⟨B,hB⟩ := hC.bddAbove
    refine ⟨B+1,C,?_⟩
    intro t n N m x y hkm hm hN
    have hu : t ≤ B := hB (show t ∈ _ from ⟨n,N,m,x,y,hkm,hN⟩)
    exact y.1.2.1.not_ge (y.row_le.trans (hu.trans ((Nat.le_succ _).trans hm)))
  · rintro ⟨hf,hw⟩ k hk
    obtain ⟨M,C,hC⟩ := hw k hk
    obtain ⟨B,hB⟩ := low_bound hf M
    refine ⟨C,(finite_toSet (range B)).subset ?_⟩
    rintro t ⟨n,N,m,x,y,hkm,hN⟩
    apply mem_range.mpr
    by_contra! ht
    have hm : m < M := lt_of_not_ge (fun h => hC x y hkm h hN)
    let L := (leftPairs t).filter fun p => 2 ≤ p.2 ∧ p.2 < M
    have hx : (n,k) ∈ L := mem_filter.mpr ⟨mem_leftPairs.mpr x,hk,hkm.trans hm⟩
    have hy : (N,m) ∈ L := mem_filter.mpr ⟨mem_leftPairs.mpr y,hk.trans hkm.le,hm⟩
    exact hkm.ne (congrArg Prod.snd (card_le_one.mp (hB t ht) _ hx _ hy))

theorem eventual_eight_of_split (hi : InteriorBound) (hs : SparseLines)
    (hf : FixedPairs) (hw : FixedWide) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → (countedPairs t).ncard ≤ 8 :=
  eventual_eight hi hs (fixed_split.mpr ⟨hf,hw⟩)

end Singmaster.Affine

