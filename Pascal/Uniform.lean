module

public import Pascal.Lines
public import Pascal.Counts

@[expose] public section

namespace Singmaster

open Finset

/-- Every left position is covered, including all boundary equalities. -/
theorem left_card_cover (t C : ℕ) :
    (leftPairs t).card ≤ C +
      ((leftPairs t).filter fun p => p.1 ≤ p.2 ^ C).card + (sparsePairs t C).card := by
  let s := (leftPairs t).filter fun p => p.2 < C
  let r := (leftPairs t).filter fun p => p.1 ≤ p.2 ^ C
  have hcover : leftPairs t ⊆ s ∪ r ∪ sparsePairs t C := by
    intro p hp
    simp only [s, r, sparsePairs, mem_union, mem_filter, hp, true_and]
    omega
  refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (small_card_le t C) _)) _

/-- A bound for every value with both input constants displayed. -/
theorem uniform_left {C t₀ : ℕ} (hC : 5 ≤ C)
    (hin : ∀ t : ℕ, t₀ ≤ t → ((leftPairs t).filter fun p => p.1 ≤ p.2 ^ C).card ≤ 2)
    (hsp : ∀ {t n N k m : ℕ}, Left t n k → Left t N m →
      C ≤ k → k < m → k ^ C < n → m ^ C < N → ∃ v, NearLine C m n N v)
    (t : ℕ) :
    (leftPairs t).card ≤ max t₀ (C + 2 + (C + 1) ^ 2) := by
  rcases lt_or_ge t t₀ with h | h
  · exact (left_card_le t).trans (le_max_of_le_left h)
  · apply le_max_of_le_right
    exact (left_card_cover t C).trans (Nat.add_le_add
      (Nat.add_le_add_left (hin t h) C) (sparse_card_le t C hC hsp))

/-- Uniform boundedness follows from the fixed-power interior estimate and
a line for each pair of sparse representations. -/
theorem singmaster_of_sparse_lines (hin : InteriorBound) (hsp : SparseLines) :
    ∃ (C : ℕ), ∀ (t : ℕ), t > 1 →
    (Singmaster.countedPairs t).Finite ∧ (Singmaster.countedPairs t).ncard ≤ C := by
  obtain ⟨C, hC, hsp⟩ := hsp
  obtain ⟨t₀, hin⟩ := hin C
  refine ⟨2 * max t₀ (C + 2 + (C + 1) ^ 2), ?_⟩
  intro t _
  exact ⟨solutions_finite t, (solutions_ncard_le t).trans
    (Nat.mul_le_mul_left 2 (uniform_left hC hin hsp t))⟩

theorem singmaster_of_allocation (hin : InteriorBound) (ha : AllocationLines) : Target :=
  singmaster_of_sparse_lines hin (sparseLines_of_allocation ha)

end Singmaster

