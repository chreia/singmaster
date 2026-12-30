module

public import Pascal.Examples.Eight
public import Pascal.Examples.Pairs

/-!
# The first entries with multiplicity at least six

For entries below 3003, only six left columns are possible. The short
lists of possible entries in columns three through six suffice to
classify all the intersections with the triangular numbers.
-/

@[expose] public section

namespace Singmaster
namespace SmallEntries

private def code (t : ℕ) : ℕ :=
  if [20,35,56,84,120,165,220,286,364,455,560,680,816,969,1140,1330,1540,1771,2024,
      2300,2600,2925].contains t then 3
  else if [70,126,210,330,495,715,1001,1365,1820,2380].contains t then 4
  else if [252,462,792,1287,2002].contains t then 5
  else if [924,1716].contains t then 6
  else 2

private def entry (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

private theorem triangular :
    ∀ n : Fin 78, 4 ≤ n.val →
      entry n.val 2 = 120 ∨ entry n.val 2 = 210 ∨ entry n.val 2 = 1540 ∨
      code (entry n.val 2) = 2 := by decide
private theorem third : ∀ n : Fin 28, 6 ≤ n.val → code (entry n.val 3) = 3 := by decide
private theorem fourth : ∀ n : Fin 18, 8 ≤ n.val → code (entry n.val 4) = 4 := by decide
private theorem fifth : ∀ n : Fin 15, 10 ≤ n.val → code (entry n.val 5) = 5 := by decide
private theorem sixth : ∀ n : Fin 14, 12 ≤ n.val → code (entry n.val 6) = 6 := by decide

private theorem certified {n k t : ℕ} (ht : t < 3003) (h : Left t n k) :
    k = 1 ∨ k = code t ∨ k = 2 ∧ (t = 120 ∨ t = 210 ∨ t = 1540) := by
  have hm := Positions3003.column_bound ht.le h
  have hr := h.2
  have hl := h.1.1
  have he : t = entry n k := h.1.2.2.symm.trans (Nat.choose_eq_descFactorial_div_factorial _ _)
  have lim (a : ℕ) (hu : 3003 ≤ a.choose k) : n < a := by
    by_contra! hbig
    exact ht.not_ge ((hu.trans (Nat.choose_le_choose k hbig)).trans_eq h.1.2.2)
  rw [he]
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · have hn := lim 78 (by rw [Nat.choose_two_right])
    have h₂ := triangular ⟨n,hn⟩ hr
    rcases h₂ with h₂ | h₂ | h₂ | h₂
    · exact .inr (.inr ⟨rfl,.inl h₂⟩)
    · exact .inr (.inr ⟨rfl,.inr (.inl h₂)⟩)
    · exact .inr (.inr ⟨rfl,.inr (.inr h₂)⟩)
    · exact .inr (.inl h₂.symm)
  · exact .inr (.inl (third ⟨n,lim 28 (by decide)⟩ hr).symm)
  · exact .inr (.inl (fourth ⟨n,lim 18 (by decide)⟩ hr).symm)
  · exact .inr (.inl (fifth ⟨n,lim 15 (by decide)⟩ hr).symm)
  · exact .inr (.inl (sixth ⟨n,lim 14 (by decide)⟩ hr).symm)

theorem at_most_six {t : ℕ} (ht : t < 3003) : (countedPairs t).ncard ≤ 6 := by
  have h : (countedPairs t).ncard ≤ 2 * ({1,code t,2} : Finset ℕ).card := by
    apply Positions.of_columns
    intro n k hk
    rcases certified ht hk with h | h | ⟨h,_⟩ <;> simp [h]
  have hs : ({1,code t,2} : Finset ℕ).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  omega

theorem at_most_four {t : ℕ} (ht : t < 3003) (h₁ : t ≠ 120) (h₂ : t ≠ 210)
    (h₃ : t ≠ 1540) : (countedPairs t).ncard ≤ 4 := by
  have h : (countedPairs t).ncard ≤ 2 * ({1,code t} : Finset ℕ).card := by
    apply Positions.of_columns
    intro n k hk
    rcases certified ht hk with h | h | ⟨_,h⟩
    · simp [h]
    · simp [h]
    · rcases h with h | h | h
      · contradiction
      · contradiction
      · contradiction
  have hs : ({1,code t} : Finset ℕ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

private theorem exceptional {t : ℕ} (h : t = 120 ∨ t = 210 ∨ t = 1540) :
    6 ≤ (countedPairs t).ncard := by
  rcases h with rfl | rfl | rfl
  · exact Positions.of_two (k := 2) (n := 16) (j := 3) (m := 10)
      (by decide) (by decide) (by decide) (by decide) (by rw [Nat.choose_two_right]) (by decide)
  · exact Positions.of_two (k := 2) (n := 21) (j := 4) (m := 10)
      (by decide) (by decide) (by decide) (by decide) (by rw [Nat.choose_two_right]) (by decide)
  · exact Positions.of_two (k := 2) (n := 56) (j := 3) (m := 22)
      (by decide) (by decide) (by decide) (by decide) (by rw [Nat.choose_two_right]) (by decide)

end SmallEntries

/-- Every entry below 3003 occurs either at most four times or exactly six. -/
theorem multiplicity_below_3003 {t : ℕ} (ht : t < 3003) :
    (countedPairs t).ncard ≤ 4 ∨ (countedPairs t).ncard = 6 ∧
      (t = 120 ∨ t = 210 ∨ t = 1540) := by
  by_cases hs : t = 120 ∨ t = 210 ∨ t = 1540
  · exact .inr ⟨Nat.le_antisymm (SmallEntries.at_most_six ht)
      (SmallEntries.exceptional hs),hs⟩
  · exact .inl (SmallEntries.at_most_four ht (by omega) (by omega) (by omega))

/-- All entries of multiplicity six before the first one of multiplicity eight. -/
theorem six_below_3003 {t : ℕ} (ht : t < 3003) :
    (countedPairs t).ncard = 6 ↔ t = 120 ∨ t = 210 ∨ t = 1540 := by
  constructor
  · intro h
    exact ((multiplicity_below_3003 ht).resolve_left (by omega)).2
  · exact fun hs => Nat.le_antisymm (SmallEntries.at_most_six ht)
      (SmallEntries.exceptional hs)

/-- The first integer to have at least eight occurrences is 3003. -/
theorem first_eight : IsLeast {t : ℕ | 8 ≤ (countedPairs t).ncard} 3003 := by
  refine ⟨eight_3003, ?_⟩
  intro t ht
  change 8 ≤ (countedPairs t).ncard at ht
  by_contra! h
  have := SmallEntries.at_most_six h
  omega

end Singmaster

