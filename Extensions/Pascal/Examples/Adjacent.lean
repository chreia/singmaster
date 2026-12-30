module

public import Pascal.Examples.Fibonacci

/-!
# Classification of adjacent equalities

In §5 of *The quadratic field ℚ(√5) and a certain Diophantine equation*
(Fibonacci Quarterly 6, 1968), D. A. Lind classifies the countedPairs to
equation (5). We prove that classification here by descent on the row.
Two successive exchanges of roots preserve the equation and decrease
the larger coordinate until the initial solution (2, 0).
<https://www.fq.math.ca/Scanned/6-3/lind.pdf>
-/

@[expose] public section

namespace Singmaster
namespace FibFamily

open Nat (fib)

/-- The two linear relations connecting successive pairs in the family. -/
theorem next_eq (i : ℕ) :
    column (i+1) + column i + 1 = 3 * row i ∧
    row (i+1) + row i = 3 * column (i+1) + 2 := by
  unfold row column
  rw [Nat.mul_succ, show 2*i+2+3 = 2*i+3+2 by omega,
    Nat.fib_add_two (n := 2*i+3), show 2*i+3+1 = 2*i+2+2 by omega,
    Nat.fib_add_two (n := 2*i+2), show 2*i+2+1 = 2*i+3 by omega,
    Nat.fib_add_two (n := 2*i+1), Nat.fib_add_two (n := 2*i)]
  constructor <;> nlinarith [cassini i]

private def equation (n k : ℕ) : Prop := n*n + k*k + k = (3*k+2)*n

private theorem equation_of_choose {n k : ℕ} (h : k < n)
    (he : n.choose k = (n-1).choose (k+1)) : equation n k := by
  have h₁ : (n-1).choose k * n = n.choose k * (n-k) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using Nat.choose_mul_succ_eq (n-1) k
  have h₂ : n*(k+1) = (n-k)*(n-1-k) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show k ≤ n-1 by omega))
    rw [← mul_assoc, h₁, he, mul_right_comm, Nat.choose_succ_right_eq,
      mul_assoc, mul_comm (n-1-k)]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n by omega)
  subst n
  rw [show k+1+r-k = r+1 by omega, show k+1+r-1-k = r by omega] at h₂
  unfold equation
  nlinarith

private theorem descend {n k : ℕ} (hk : 0 < k) (hn : k < n)
    (h : equation n k) :
    ∃ a b : ℕ, b < a ∧ a < n ∧ equation a b ∧ k+b+1 = 3*a ∧ n+a = 3*k+2 := by
  unfold equation at *
  have h₁ : 2*k+2 < n := by
    have hn' : k+1 < n := by
      by_contra! hsmall
      rw [show n = k+1 by omega] at h
      nlinarith
    by_contra! hsmall
    nlinarith [Nat.mul_le_mul_right n hsmall, Nat.mul_lt_mul_of_pos_left hn' hk]
  have h₂ : n ≤ 3*k+2 := by
    by_contra! hlarge
    nlinarith [Nat.mul_lt_mul_of_pos_right hlarge (hk.trans hn)]
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h₂
  have hak : a < k := by omega
  have qa : a*a + k*k + k = (3*k+2)*a := by
    rw [ha] at h ⊢
    nlinarith
  have ha₂ : 2 ≤ a := by
    by_contra! hsmall
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · nlinarith
    · by_cases hlarge : 3 ≤ k
      · nlinarith [Nat.mul_le_mul_right k hlarge]
      · rw [show k = 2 by omega] at qa
        contradiction
  have h₃ : k+1 ≤ 3*a := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul_right a ha₂, Nat.mul_lt_mul_of_pos_left hlarge hk]
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h₃
  have hprod : a*a = k*b+2*a := by
    have hh := congrArg (fun t : ℕ => k*t) hb
    nlinarith
  have hba : b < a := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul hak.le hlarge]
  refine ⟨a,b,hba,hak.trans hn, ?_,by omega,ha.symm⟩
  have hh := congrArg (fun t : ℕ => b*t) hb
  nlinarith

private theorem solve {n k : ℕ} (hn : k < n) (h : equation n k) :
    ∃ i, n = row i ∧ k = column i := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · unfold equation at h
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero] at h
      exact ⟨0, (Nat.eq_of_mul_eq_mul_right hn h).trans (by decide), by decide⟩
    obtain ⟨a,b,hba,han,hab,hk',hn'⟩ := descend hk hn h
    obtain ⟨i,rfl,rfl⟩ := ih a han hba hab
    have := next_eq i
    exact ⟨i+1,by omega,by omega⟩

/-- Every equality at these two neighboring positions belongs to the
Fibonacci family, including the boundary solution at index zero. -/
theorem classify {n k : ℕ} (h : k < n) :
    n.choose k = (n-1).choose (k+1) ↔ ∃ i, n = row i ∧ k = column i := by
  refine ⟨fun he => solve h (equation_of_choose h he), ?_⟩
  rintro ⟨i,rfl,rfl⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · decide
  exact identity hi

theorem column_lt_row (i : ℕ) : column i < row i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · decide
  have := (range hi).2.2
  omega

theorem column_next (i : ℕ) : 2 * row i ≤ column (i+1) := by
  have := (next_eq i).1
  have := column_lt_row i
  omega

theorem row_mono : StrictMono row := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (column_next i))
    (column_lt_row (i+1))

/-- The row determines the unique Fibonacci parameter. -/
theorem classify_unique {n k : ℕ} (h : k < n) (he : n.choose k = (n-1).choose (k+1)) :
    ∃! i, n = row i ∧ k = column i := by
  obtain ⟨i, hi⟩ := (classify h).mp he
  exact ⟨i,hi,fun j hj => row_mono.injective (hj.1.symm.trans hi.1)⟩

end FibFamily

end Singmaster

