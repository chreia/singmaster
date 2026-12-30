module

public import Pascal.Basic

/-!
# Counting positions from the left half

A set of possible left columns bounds the number of rows by its size.
Two nontrivial positions strictly left of center in distinct columns
give six positions once their reflections and the outer pair are included.
-/

@[expose] public section

namespace Singmaster
namespace Positions

private def cover (t : ℕ) : Finset (ℕ × ℕ) :=
  leftPairs t ∪ (leftPairs t).image (fun p => (p.1,p.1-p.2))

private theorem subset (t : ℕ) : countedPairs t ⊆ ↑(cover t) := by
  rintro ⟨n,k⟩ h
  change Rep t n k at h
  apply Finset.mem_union.mpr
  by_cases hhalf : 2*k ≤ n
  · exact .inl (mem_leftPairs.mpr ⟨h,hhalf⟩)
  obtain ⟨hk,hn,he⟩ := h
  refine .inr (Finset.mem_image.mpr ⟨(n,n-k), mem_leftPairs.mpr
    ⟨⟨by omega,by omega,(Nat.choose_symm hn.le).trans he⟩,by omega⟩,?_⟩)
  exact Prod.ext rfl (Nat.sub_sub_self hn.le)

/-- An upper bound using any finite set of possible left columns. -/
theorem of_columns {t : ℕ} (s : Finset ℕ)
    (h : ∀ {n k : ℕ}, Left t n k → k ∈ s) : (countedPairs t).ncard ≤ 2*s.card := by
  have hcard : (leftPairs t).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · rintro ⟨n,k⟩ hp
      exact h (mem_leftPairs.mp hp)
    · rintro ⟨n,k⟩ hp ⟨m,l⟩ hq hkl
      change k = l at hkl
      subst l
      exact Prod.ext ((mem_leftPairs.mp hp).unique_row (mem_leftPairs.mp hq)) rfl
  have hc := Set.ncard_le_ncard (subset t) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset,cover] at hc
  rw [two_mul]
  exact hc.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hcard (Finset.card_image_le.trans hcard)))

private theorem both {t n k : ℕ} (h : Left t n k) :
    (n,k) ∈ countedPairs t ∧ (n,n-k) ∈ countedPairs t := by
  obtain ⟨⟨hk, hn, he⟩, hh⟩ := h
  exact ⟨⟨hk, hn, he⟩, ⟨by omega, by omega, (Nat.choose_symm hn.le).trans he⟩⟩

/-- A central coefficient above the entry rules out its column and every
later one in the left half. -/
theorem column_lt {t n k u : ℕ} (h : Left t n k) (hu : t < (2*u).choose u) : k < u := by
  by_contra! hlarge
  have h₁ : n.choose u ≤ n.choose k := by
    suffices ∀ j, u ≤ j → 2*j ≤ n → n.choose u ≤ n.choose j from this k hlarge h.2
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have h₂ := Nat.choose_le_choose u ((Nat.mul_le_mul_left 2 hlarge).trans h.2)
  exact hu.not_ge ((h₂.trans h₁).trans_eq h.1.2.2)

/-- Two distinct nontrivial columns strictly to the left of the center suffice. -/
theorem of_two {t n k m j : ℕ} (hk : 2 ≤ k) (hkj : k < j)
    (hn : 2*k < n) (hm : 2*j < m)
    (he : n.choose k = t) (he' : m.choose j = t) :
    6 ≤ (countedPairs t).ncard := by
  have h : Left t n k := ⟨⟨by omega, by omega, he⟩, by omega⟩
  have ht := h.row_le
  have h' : Left t m j := ⟨⟨by omega, by omega, he'⟩, by omega⟩
  have ht' := h'.row_le
  have h₁ : Left t t 1 := ⟨⟨by decide, by omega, Nat.choose_one_right _⟩, by omega⟩
  let S : Finset (ℕ × ℕ) := {(t,1),(t,t-1),(n,k),(n,n-k),(m,j),(m,m-j)}
  have hs : (S : Set (ℕ × ℕ)) ⊆ countedPairs t := by
    intro p hp
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (both h₁).1
    · exact (both h₁).2
    · exact (both h).1
    · exact (both h).2
    · exact (both h').1
    · exact (both h').2
  have hc : S.card = 6 := by
    unfold S
    repeat rw [Finset.card_insert_of_notMem (by simp; omega)]
    rfl
  have hbound := Set.ncard_le_ncard hs ((Finset.finite_toSet _).subset (subset t))
  rw [Set.ncard_coe_finset, hc] at hbound
  exact hbound

end Positions

end Singmaster

