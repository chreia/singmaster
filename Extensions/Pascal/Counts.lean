module

public import Pascal.Basic

@[expose] public section

namespace Singmaster

/-- Reflect a position across the central axis of its row. -/
def reflectPair (x : ℕ × ℕ) : ℕ × ℕ := (x.1, x.1 - x.2)

/-- Every solution is either on the left or is the reflection of one there. -/
theorem solutions_subset_union (t : ℕ) :
    countedPairs t ⊆
      (↑(leftPairs t ∪ (leftPairs t).image reflectPair) : Set (ℕ × ℕ)) := by
  rintro ⟨n, m⟩ h
  change Rep t n m at h
  apply Finset.mem_union.mpr
  by_cases hleft : 2 * m ≤ n
  · exact Or.inl (mem_leftPairs.mpr ⟨h, hleft⟩)
  · obtain ⟨hm, hmn, heq⟩ := h
    have hright : Left t n (n - m) :=
      ⟨⟨by omega, by omega, (Nat.choose_symm hmn.le).trans heq⟩, by omega⟩
    refine Or.inr (Finset.mem_image.mpr ⟨(n, n - m), mem_leftPairs.mpr hright, ?_⟩)
    exact Prod.ext rfl (Nat.sub_sub_self hmn.le)

theorem solutions_finite (t : ℕ) : (countedPairs t).Finite :=
  (Finset.finite_toSet _).subset (solutions_subset_union t)

/-- Counting both sides separately is an upper bound, including on central rows. -/
theorem solutions_ncard_le (t : ℕ) :
    (countedPairs t).ncard ≤ 2 * (leftPairs t).card := by
  refine (Set.ncard_le_ncard (solutions_subset_union t) (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

private theorem subset_card_le {t b : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ⊆ leftPairs t)
    (h : ∀ p ∈ s, p.2 ≤ b) : s.card ≤ b := by
  calc
    s.card ≤ (Finset.range b).card := by
      apply Finset.card_le_card_of_injOn (fun a : ℕ × ℕ => a.2 - 1)
      · rintro ⟨n, m⟩ hm
        have hleft := mem_leftPairs.mp (hs hm)
        have hm0 := hleft.1.1
        have hmb : m ≤ b := h (n, m) hm
        exact Finset.mem_range.mpr (show m - 1 < b by omega)
      · rintro ⟨n, m⟩ hn ⟨N, k⟩ hN hmk
        have hl := mem_leftPairs.mp (hs hn)
        have hr := mem_leftPairs.mp (hs hN)
        have hm0 := hl.1.1
        have hk0 := hr.1.1
        change m - 1 = k - 1 at hmk
        have heq : m = k := by omega
        subst k
        exact Prod.ext (hl.unique_row hr) rfl
    _ = b := Finset.card_range b

/-- The short lower indices give at most one left position each. -/
theorem small_card_le (t C : ℕ) :
    ((leftPairs t).filter (fun p => p.2 < C)).card ≤ C :=
  subset_card_le (Finset.filter_subset _ _) fun _ hp => (Finset.mem_filter.mp hp).2.le

theorem left_card_le_of_positive_range {t b : ℕ} (h : ∀ n m, Left t n m → m ≤ b) :
    (leftPairs t).card ≤ b :=
  subset_card_le (t := t) (fun _ hp => hp) fun _ hp => h _ _ (mem_leftPairs.mp hp)

theorem left_card_le_of_le {t b : ℕ} (h : ∀ n m, Left t n m → m ≤ b) :
    (leftPairs t).card ≤ b + 1 :=
  (left_card_le_of_positive_range h).trans (Nat.le_succ b)

theorem left_card_le (t : ℕ) : (leftPairs t).card ≤ t + 1 := by
  exact left_card_le_of_le fun _ _ h => h.1.2.1.le.trans h.row_le

private theorem two_pow_le_middle (m : ℕ) : 2 ^ m ≤ (2 * m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih.trans (Nat.choose_le_succ (2 * m) m)
    rw [Nat.mul_succ, Nat.choose_succ_succ' (2 * m + 1) m, Nat.choose_symm_half,
        pow_succ, mul_two]
    exact Nat.add_le_add h h

/-- The lower index is bounded by the binary logarithm of the entry. -/
theorem Left.index_le_log2 {t n m : ℕ} (h : Left t n m) : m ≤ Nat.log2 t := by
  have hpow : 2 ^ m ≤ t :=
    (two_pow_le_middle m).trans ((Nat.choose_le_choose m h.2).trans_eq h.1.2.2)
  have ht : t ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hpow).ne'
  exact (Nat.le_log2 ht).mpr hpow

theorem solutions_ncard_le_log2 (t : ℕ) :
    (countedPairs t).ncard ≤ 2 * Nat.log2 t :=
  (solutions_ncard_le t).trans
    (Nat.mul_le_mul_left 2 (left_card_le_of_positive_range fun _ _ h => h.index_le_log2))

end Singmaster
