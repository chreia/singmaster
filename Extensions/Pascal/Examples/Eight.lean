module

public import Pascal.Examples.Pairs

/-!
# The complete set of positions of 3003

The central coefficient in row fourteen already exceeds 3003. Monotonicity
therefore limits the search to the first six columns of the left half.
-/

@[expose] public section

namespace Singmaster

namespace Positions3003

theorem column_bound {t n k : ℕ} (ht : t ≤ 3003) (h : Left t n k) : k < 7 := by
  exact Positions.column_lt h (ht.trans_lt (by decide))

private theorem triangular : (78:ℕ).choose 2 = 3003 := by
  rw [Nat.choose_two_right]

private theorem columns {n k : ℕ} (h : Left 3003 n k) :
    k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6 := by
  have hpos := h.1.1
  have hsmall := column_bound le_rfl h
  have skip (m a : ℕ) (hl : a.choose m < 3003) (hu : 3003 < (a+1).choose m) :
      k ≠ m := by
    rintro rfl
    rcases le_or_gt n a with hna | hna
    · exact hl.not_ge (h.1.2.2.ge.trans (Nat.choose_le_choose k hna))
    · exact hu.not_ge ((Nat.choose_le_choose k hna).trans_eq h.1.2.2)
  have h₃ := skip 3 27 (by decide) (by decide)
  have h₄ := skip 4 17 (by decide) (by decide)
  omega

private theorem left {n k : ℕ} (h : Left 3003 n k) :
    n = 3003 ∧ k = 1 ∨ n = 78 ∧ k = 2 ∨ n = 15 ∧ k = 5 ∨ n = 14 ∧ k = 6 := by
  rcases columns h with rfl | rfl | rfl | rfl
  · exact .inl ⟨by simpa using h.1.2.2, rfl⟩
  · exact .inr (.inl ⟨h.unique_row ⟨⟨by decide, by decide, triangular⟩, by decide⟩, rfl⟩)
  · exact .inr (.inr (.inl ⟨h.unique_row (by decide), rfl⟩))
  · exact .inr (.inr (.inr ⟨h.unique_row (by decide), rfl⟩))

end Positions3003

/-- The eight positions, including their reflections in the right half. -/
theorem solutions_3003_eq : countedPairs 3003 =
    (↑({(3003,1), (3003,3002), (78,2), (78,76), (15,5), (15,10), (14,6), (14,8)} :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  ext ⟨n,k⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, hn, he⟩
    change 1 ≤ k at hk
    change k < n at hn
    change n.choose k = 3003 at he
    by_cases h : 2*k ≤ n
    · have := Positions3003.left (n := n) (k := k) ⟨⟨hk,hn,he⟩,h⟩
      rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    · have := Positions3003.left (n := n) (k := n-k)
        ⟨⟨by omega,by omega,(Nat.choose_symm hn.le).trans he⟩,by omega⟩
      have hback := Nat.sub_sub_self hn.le
      rcases this with ⟨rfl, hh⟩ | ⟨rfl, hh⟩ | ⟨rfl, hh⟩ | ⟨rfl, hh⟩ <;>
        rw [hh] at hback <;> rw [← hback] <;> decide
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> refine ⟨by decide, by decide, ?_⟩
    · exact Nat.choose_one_right _
    · exact (Nat.choose_symm (by decide : 1 ≤ 3003)).trans (Nat.choose_one_right _)
    · exact Positions3003.triangular
    · exact (Nat.choose_symm (by decide : 2 ≤ 78)).trans Positions3003.triangular
    all_goals decide

/-- Exactly eight occurrences of 3003. -/
theorem exact_3003 : (countedPairs 3003).ncard = 8 := by
  rw [solutions_3003_eq, Set.ncard_coe_finset]
  decide

/-- Any uniform bound for Pascal's triangle must be at least eight. -/
theorem eight_3003 : 8 ≤ (countedPairs 3003).ncard := exact_3003.ge

end Singmaster

