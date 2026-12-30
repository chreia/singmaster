module

public import Columns.Tail
public import Pascal.Numeric.Central

/-!
# Central positions and the parity of the count

Reflection pairs all positions except a possible center. For large values
having a center the interior contributes at most one left position. Under
sparse uniqueness, there are at most five positions in total in that case.
-/

@[expose] public section

namespace Singmaster.Affine

open Finset

private def centers (t : ℕ) := (leftPairs t).filter fun p => 2 * p.2 = p.1

private theorem reflected_count (t : ℕ) :
    (countedPairs t).ncard + (centers t).card = 2 * (leftPairs t).card := by
  have eq : countedPairs t =
      (↑(leftPairs t ∪ (leftPairs t).image reflectPair) : Set (ℕ × ℕ)) := by
    refine Set.Subset.antisymm (solutions_subset_union t) ?_
    intro p hp
    rcases mem_union.mp hp with hl | hr
    · exact (mem_leftPairs.mp hl).1
    obtain ⟨⟨n,k⟩,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨⟨hk,hn,ht⟩,_⟩ := mem_leftPairs.mp hx
    exact ⟨by change 1 ≤ n-k; omega, by change n-k < n; omega,
      (Nat.choose_symm hn.le).trans ht⟩
  have inj : Set.InjOn reflectPair (leftPairs t : Set (ℕ × ℕ)) := by
    rintro ⟨n,k⟩ hx ⟨N,m⟩ hy he
    have hk := (mem_leftPairs.mp hx).1.2.1
    have hm := (mem_leftPairs.mp hy).1.2.1
    have h₁ : n = N := congrArg Prod.fst he
    have h₂ : n-k = N-m := congrArg Prod.snd he
    exact Prod.ext h₁ (show k = m by omega)
  have hfix : leftPairs t ∩ (leftPairs t).image reflectPair = centers t := by
    ext ⟨n,k⟩
    rw [centers, mem_inter, mem_filter]
    refine and_congr_right fun hx => ?_
    have hk := (mem_leftPairs.mp hx).2
    constructor
    · intro hi
      obtain ⟨⟨N,m⟩,hy,he⟩ := mem_image.mp hi
      have hm := (mem_leftPairs.mp hy).2
      have h₁ : N = n := congrArg Prod.fst he
      have h₂ : N-m = k := congrArg Prod.snd he
      exact show 2*k = n by omega
    · intro he
      change 2*k = n at he
      exact mem_image.mpr ⟨(n,k),hx,Prod.ext rfl (show n-k = k by omega)⟩
  rw [eq, Set.ncard_coe_finset, ← hfix, card_union_add_card_inter,
    card_image_of_injOn inj, two_mul]

private theorem centers_pos {t : ℕ} :
    0 < (centers t).card ↔ ∃ m : ℕ, Left t (2*m) m := by
  rw [card_pos]
  constructor
  · rintro ⟨⟨n,k⟩,hp⟩
    obtain ⟨hx,he⟩ := mem_filter.mp hp
    change 2*k = n at he
    subst n
    exact ⟨k,mem_leftPairs.mp hx⟩
  · rintro ⟨m,h⟩
    exact ⟨(2*m,m),mem_filter.mpr ⟨mem_leftPairs.mpr h,rfl⟩⟩

/-- An odd count is equivalent to the presence of a central position. -/
theorem odd_iff_central (t : ℕ) :
    Odd (countedPairs t).ncard ↔ ∃ m : ℕ, Left t (2*m) m := by
  have hcard : (centers t).card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨n,k⟩ hx ⟨N,m⟩ hy
    obtain ⟨hx,hk⟩ := mem_filter.mp hx
    obtain ⟨hy,hm⟩ := mem_filter.mp hy
    change 2*k = n at hk
    change 2*m = N at hm
    subst n N
    have x := mem_leftPairs.mp hx
    have y := mem_leftPairs.mp hy
    have he := Nat.le_antisymm (Numeric.central_index_le y x) (Numeric.central_index_le x y)
    rw [he]
  rw [Nat.odd_iff, ← centers_pos]
  have he := reflected_count t
  omega

/-- With a central position, the other left positions come from the
first column and at most one nontrivial sparse column. -/
theorem eventual_central_five (h : FullSparse) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (∃ m : ℕ, Left t (2*m) m) → (countedPairs t).ncard ≤ 5 := by
  obtain ⟨C,B,hB⟩ := h
  refine ⟨max B (2^((2^(2^(5000000*(C+1))))^(C+1))), ?_⟩
  rintro t ht ⟨m,hm⟩
  obtain ⟨hb,ha⟩ := max_le_iff.mp ht
  let X := (leftPairs t).filter fun p => 2 ≤ p.2 ∧ p.2^C < p.1
  have hX : X.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨n,k⟩ hx ⟨N,l⟩ hy
    obtain ⟨hx,hk,hn⟩ := mem_filter.mp hx
    obtain ⟨hy,hl,hN⟩ := mem_filter.mp hy
    have x := mem_leftPairs.mp hx
    have y := mem_leftPairs.mp hy
    rcases lt_trichotomy k l with h | h | h
    · exact (hB hb x y hk h hn hN).elim
    · subst l
      exact Prod.ext (x.unique_row y) rfl
    · exact (hB hb y x hl h hN hn).elim
  have hs : leftPairs t ⊆ insert (t,1) (insert (2*m,m) X) := by
    rintro ⟨n,k⟩ hp
    have x := mem_leftPairs.mp hp
    simp only [mem_insert, Prod.mk.injEq]
    rcases eq_or_ne k 1 with hk | hk
    · subst k
      exact Or.inl ⟨by simpa using x.1.2.2,rfl⟩
    right
    rcases le_or_gt n (k^C) with hn | hn
    · exact Or.inl (Numeric.central_unique_at C ha hm x hn)
    · have hk₀ := x.1.1
      exact Or.inr (mem_filter.mpr ⟨hp,show 2 ≤ k by omega,hn⟩)
  have hleft : (leftPairs t).card ≤ 3 :=
    (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right hX 1)) 1))
  have hcount := reflected_count t
  have hpos : 0 < (centers t).card := centers_pos.mpr ⟨m,hm⟩
  omega

/-- Sparse uniqueness leaves eight as the only possible count above six
for sufficiently large values. -/
theorem eventual_six_or_eight (h : FullSparse) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (countedPairs t).ncard ≤ 6 ∨ (countedPairs t).ncard = 8 := by
  obtain ⟨A,hA⟩ := eventual_eight_of_full Numeric.interior h
  obtain ⟨B,hB⟩ := eventual_central_five h
  refine ⟨max A B, ?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  have h₈ := hA t ha
  by_cases ho : Odd (countedPairs t).ncard
  · exact Or.inl ((hB t hb ((odd_iff_central t).mp ho)).trans (by decide))
  rw [Nat.odd_iff] at ho
  omega

/-- Only finitely many values can occur exactly seven times. -/
theorem finite_seven (h : FullSparse) : {t : ℕ | (countedPairs t).ncard = 7}.Finite := by
  obtain ⟨T,hT⟩ := eventual_six_or_eight h
  apply (finite_toSet (range T)).subset
  intro t ht
  change (countedPairs t).ncard = 7 at ht
  apply mem_range.mpr
  by_contra! hb
  have := hT t hb
  omega

end Singmaster.Affine
