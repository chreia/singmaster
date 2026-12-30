module

public import Pascal.Examples
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Frequencies and nontrivial positions

Only the left half of a row is counted, and the first column is omitted.
A value with one such position has multiplicity three at the center and
four off the center. Every further position accounts for one repetition
in the sum over columns.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Frequencies

open Finset

variable {t n k X : ℕ}

/-- The nontrivial positions on and to the left of the central axis. -/
def positions (t : ℕ) : Finset (ℕ × ℕ) := (leftPairs t).filter fun p => 2 ≤ p.2

@[simp] theorem mem_positions : (n,k) ∈ positions t ↔ Left t n k ∧ 2 ≤ k := by
  simp [positions]

/-- Number of distinct values at most X with exactly m occurrences. -/
def exactly (m X : ℕ) :=
  ((range (X+1)).filter fun t => (countedPairs t).ncard = m).card

/-- Number of distinct values at most X with at least m occurrences. -/
def atLeast (m X : ℕ) :=
  ((range (X+1)).filter fun t => m ≤ (countedPairs t).ncard).card

def total (X : ℕ) := ∑ t ∈ range (X+1), (positions t).card

def excess (X : ℕ) := ∑ t ∈ range (X+1), ((positions t).card - 1)

theorem split_count (m X : ℕ) : atLeast m X = exactly m X + atLeast (m+1) X := by
  unfold atLeast exactly
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> omega

theorem index_le (x : Left t n k) (ht : t ≤ X) : k ≤ Nat.log2 X := by
  refine x.index_le_log2.trans ?_
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_monotone ht

private theorem left_count (ht : 2 ≤ t) :
    (leftPairs t).card = (positions t).card + 1 := by
  have he : leftPairs t = insert (t,1) (positions t) := by
    ext ⟨n,k⟩
    rw [mem_leftPairs,mem_insert,mem_positions]
    constructor
    · intro x
      by_cases hk : k = 1
      · subst k
        exact Or.inl (Prod.ext (by simpa using x.1.2.2) rfl)
      exact Or.inr ⟨x, by have := x.1.1; omega⟩
    · rintro (he | ⟨x,_⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨⟨by decide, by omega, Nat.choose_one_right _⟩,by omega⟩
      exact x
  rw [he, card_insert_of_notMem (by simp)]

private def centers (t : ℕ) := (leftPairs t).filter fun p => 2*p.2 = p.1

private theorem center_unique (t : ℕ) : (centers t).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨n,k⟩ hx ⟨N,m⟩ hy
  obtain ⟨hx,hk⟩ := mem_filter.mp hx
  obtain ⟨hy,hm⟩ := mem_filter.mp hy
  change 2*k = n at hk
  change 2*m = N at hm
  subst n N
  have x := mem_leftPairs.mp hx
  have y := mem_leftPairs.mp hy
  rcases lt_trichotomy k m with h | rfl | h
  · have := x.row_strict_anti y h
    omega
  · rfl
  · have := y.row_strict_anti x h
    omega

private theorem identity (ht : 2 ≤ t) :
    (countedPairs t).ncard + (centers t).card = 2 * ((positions t).card + 1) := by
  rw [← left_count ht]
  exact solutions_ncard_add_central _

private theorem small (ht : t < 2) : (countedPairs t).ncard = 0 ∧ (positions t).card = 0 := by
  have h : leftPairs t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨n,k⟩ hx
    have x := mem_leftPairs.mp hx
    have := x.row_le
    have := x.1.1
    have := x.2
    omega
  have hb := solutions_ncard_le t
  simp only [h, card_empty, Nat.mul_zero] at hb
  exact ⟨by omega, by simp [positions,h]⟩

theorem three_iff (t : ℕ) :
    3 ≤ (countedPairs t).ncard ↔ 1 ≤ (positions t).card := by
  rcases lt_or_ge t 2 with ht | ht
  · obtain ⟨h,h'⟩ := small ht
    omega
  have := identity ht
  have := center_unique t
  omega

theorem five_iff (t : ℕ) :
    5 ≤ (countedPairs t).ncard ↔ 2 ≤ (positions t).card := by
  rcases lt_or_ge t 2 with ht | ht
  · obtain ⟨h,h'⟩ := small ht
    omega
  have := identity ht
  have := center_unique t
  omega

theorem three_central (ht : (countedPairs t).ncard = 3) :
    ∃ k, 2 ≤ k ∧ Left t (2*k) k := by
  have h₂ : 2 ≤ t := by
    by_contra! h
    have := (small h).1
    omega
  have hc : 0 < (centers t).card := by have := identity h₂; omega
  obtain ⟨⟨n,k⟩,hx⟩ := card_pos.mp hc
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  change 2*k = n at he
  subst n
  have x := mem_leftPairs.mp hx
  refine ⟨k,?_,x⟩
  have hk := x.1.1
  by_contra! h
  obtain rfl : k = 1 := by omega
  have h₂' : t = 2 := by simpa using x.1.2.2.symm
  have hpos := (three_iff t).mp ht.ge
  obtain ⟨⟨m,j⟩,hy⟩ := card_pos.mp hpos
  obtain ⟨y,hj⟩ := mem_positions.mp hy
  have := y.row_le
  have := y.2
  omega

theorem three_bound (X : ℕ) : exactly 3 X ≤ Nat.log2 X - 1 := by
  let S := (Icc 2 (Nat.log2 X)).image (fun k => (2*k).choose k)
  have hS : S.card ≤ Nat.log2 X - 1 :=
    card_image_le.trans (by rw [Nat.card_Icc]; omega)
  apply le_trans _ hS
  apply card_le_card
  intro t ht
  obtain ⟨ht,h⟩ := mem_filter.mp ht
  obtain ⟨k,hk,x⟩ := three_central h
  exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk,index_le x (Nat.le_of_lt_succ (mem_range.mp ht))⟩,
    x.1.2.2⟩

theorem total_identity (X : ℕ) :
    total X = atLeast 4 X + exactly 3 X + excess X := by
  rw [Nat.add_comm (atLeast 4 X), ← split_count 3]
  unfold total atLeast excess
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [three_iff]
  split_ifs <;> omega

theorem total_four (X : ℕ) :
    total X = exactly 4 X + atLeast 5 X + exactly 3 X + excess X := by
  rw [total_identity,split_count 4]

theorem five_le_excess (X : ℕ) : atLeast 5 X ≤ excess X := by
  unfold atLeast excess
  rw [card_filter]
  refine sum_le_sum fun t _ => ?_
  simp only [five_iff]
  split_ifs <;> omega

/-- The excess also bounds total multiplicity above four. -/
theorem mass_bound (X : ℕ) :
    ∑ t ∈ range (X+1), ((countedPairs t).ncard - 4) ≤ 2*excess X := by
  unfold excess
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rcases lt_or_ge t 2 with ht | ht
  · obtain ⟨h,h'⟩ := small ht
    omega
  have := identity ht
  omega

theorem tail_bound (m X : ℕ) : (m-4)*atLeast m X ≤ 2*excess X := by
  refine le_trans ?_ (mass_bound X)
  unfold atLeast
  rw [card_filter,mul_sum]
  refine sum_le_sum fun t _ => ?_
  split_ifs <;> simp only [mul_one,mul_zero] <;> omega

end Singmaster.Frequencies
