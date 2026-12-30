module

public import Pascal.Counts

/-!
# Counting left positions and their reflections
-/

@[expose] public section

namespace Singmaster

private theorem reflect_left {n m t : ℕ} (h : Left t n m) :
    reflectPair (n, m) ∈ countedPairs t := by
  obtain ⟨⟨hm, hmn, heq⟩, _⟩ := h
  exact ⟨by omega, by omega, (Nat.choose_symm hmn.le).trans heq⟩

private theorem solutions_eq_union (t : ℕ) :
    countedPairs t =
      (↑(leftPairs t ∪ (leftPairs t).image reflectPair) : Set (ℕ × ℕ)) := by
  refine Set.Subset.antisymm (solutions_subset_union t) ?_
  rintro ⟨n, m⟩ h
  rcases Finset.mem_union.mp h with hleft | hright
  · exact (mem_leftPairs.mp hleft).1
  · obtain ⟨⟨N, k⟩, hk, eq⟩ := Finset.mem_image.mp hright
    rw [← eq]
    exact reflect_left (mem_leftPairs.mp hk)

private theorem reflect_inj (t : ℕ) :
    Set.InjOn reflectPair (leftPairs t : Set (ℕ × ℕ)) := by
  rintro ⟨n, m⟩ hn ⟨N, k⟩ hN h
  have hm := (mem_leftPairs.mp hn).1.2.1
  have hk := (mem_leftPairs.mp hN).1.2.1
  have hrow : n = N := congrArg Prod.fst h
  have hcol : n - m = N - k := congrArg Prod.snd h
  exact Prod.ext hrow (show m = k from by omega)

private theorem reflect_inter (t : ℕ) :
    leftPairs t ∩ (leftPairs t).image reflectPair =
    (leftPairs t).filter (fun p => 2 * p.2 = p.1) := by
  ext ⟨n, m⟩
  constructor
  · intro h
    obtain ⟨hleft, hright⟩ := Finset.mem_inter.mp h
    have hem := (mem_leftPairs.mp hleft).2
    obtain ⟨⟨N, k⟩, hk, eq⟩ := Finset.mem_image.mp hright
    have hek := (mem_leftPairs.mp hk).2
    have hrow : N = n := congrArg Prod.fst eq
    have hcol : N - k = m := congrArg Prod.snd eq
    exact Finset.mem_filter.mpr ⟨hleft, show 2 * m = n from by omega⟩
  · intro h
    obtain ⟨hleft, heq⟩ := Finset.mem_filter.mp h
    change 2 * m = n at heq
    exact Finset.mem_inter.mpr ⟨hleft, Finset.mem_image.mpr
      ⟨(n, m), hleft, Prod.ext rfl (show n - m = m from by omega)⟩⟩

/-- Central positions contribute once to the full count and twice to the doubled left count. -/
theorem solutions_ncard_add_central (t : ℕ) :
    (countedPairs t).ncard +
      ((leftPairs t).filter (fun p => 2 * p.2 = p.1)).card =
      2 * (leftPairs t).card := by
  rw [solutions_eq_union, Set.ncard_coe_finset, ← reflect_inter,
    Finset.card_union_add_card_inter, Finset.card_image_of_injOn (reflect_inj t), two_mul]

private theorem strict_choose_step {n k : ℕ} (h : 2 * (k + 1) ≤ n) :
    n.choose k < n.choose (k + 1) := by
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hp : n.choose k * (k + 1) < n.choose (k + 1) * (k + 1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  exact Nat.lt_of_mul_lt_mul_right hp

private theorem strict_choose_left {n k m : ℕ} (h : k < m) (hm : 2 * m ≤ n) :
    n.choose k < n.choose m := by
  change k + 1 ≤ m at h
  induction m, h using Nat.le_induction with
  | base => exact strict_choose_step hm
  | succ j _ ih =>
    exact (ih (by omega)).trans (strict_choose_step hm)

/-- At the same value, a larger index on the left implies a smaller row number. -/
theorem Left.row_strict_anti {t n k N m : ℕ} (hk : Left t n k) (hm : Left t N m)
    (h : k < m) : N < n := by
  have hsmall : N.choose k < n.choose k :=
    (strict_choose_left h hm.2).trans_eq (hm.1.2.2.trans hk.1.2.2.symm)
  exact lt_of_not_ge fun hbad => hsmall.not_ge (Nat.choose_le_choose k hbad)

theorem Left.unique_index {t n k m : ℕ} (hk : Left t n k) (hm : Left t n m) : k = m := by
  rcases lt_trichotomy k m with h | h | h
  · exact (lt_irrefl _ (hk.row_strict_anti hm h)).elim
  · exact h
  · exact (lt_irrefl _ (hm.row_strict_anti hk h)).elim

end Singmaster
