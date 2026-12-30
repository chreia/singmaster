module

public import Schedule.AssembleBound

/-!
# A direct certificate for the arithmetic ceiling logarithm

The invariant used here keeps only positivity of the quotient and the
lower bound that it gives on the current power.
-/

@[expose] public section

namespace Singmaster.Numerals.Setup

private theorem quotient {n b k : ℕ} (hn : 1 < n) (hb : 1 < b) (hk : n < b^k) :
    1 ≤ (Nat.clog.go n b k).1 ∧
    (Nat.clog.go n b k).1 * n ≤ b ^ ((Nat.clog.go n b k).2 + 1) := by
  induction k generalizing b with
  | zero =>
    rw [Nat.pow_zero] at hk
    exact False.elim ((Nat.not_lt_of_le hn.le) hk)
  | succ k ih =>
    rw [Nat.clog.go]
    have hp := Nat.zero_lt_of_lt hn
    have hbp := Nat.zero_lt_of_lt hb
    rcases (Nat.lt_or_ge b n).symm with hl | hl
    · rw [ite_eq_left hl]
      exact ⟨(Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.one_mul]; exact hl),
        by simpa only [Nat.zero_add, Nat.pow_one] using Nat.div_mul_le_self b n⟩
    rw [ite_eq_right (Nat.not_le_of_lt hl)]
    have h₀ : 1 ≤ k := by
      rcases k with _|k
      · rw [Nat.pow_one] at hk
        exact False.elim ((Nat.not_lt_of_le hl.le) hk)
      exact Nat.succ_pos k
    have h₁ : n < (b*b)^k := by
      rw [← Nat.pow_two, ← Nat.pow_mul]
      exact Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right hbp (by rw [Nat.two_mul]; exact Nat.add_le_add_left h₀ k))
    have h₂ : 1 < b*b := Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right b hbp)
    obtain ⟨hpos,he⟩ := ih h₂ h₁
    rw [← Nat.pow_two, ← Nat.pow_mul, Nat.mul_add, Nat.mul_one, Nat.pow_two] at he
    let q := (Nat.clog.go n (b*b) k).1
    let e := (Nat.clog.go n (b*b) k).2
    change q*n ≤ b^(2*e+2) at he
    change 1 ≤ (if q < b then (q,2*e+1) else (q/b,2*e)).1 ∧
      (if q < b then (q,2*e+1) else (q/b,2*e)).1*n ≤
        b^((if q < b then (q,2*e+1) else (q/b,2*e)).2 + 1)
    rcases Nat.lt_or_ge q b with hq | hq
    · rw [ite_eq_left hq]
      exact ⟨hpos,he⟩
    rw [ite_eq_right (Nat.not_lt_of_le hq)]
    refine ⟨(Nat.le_div_iff_mul_le hbp).mpr (by rw [Nat.one_mul]; exact hq), ?_⟩
    change q/b*n ≤ b^(2*e+1)
    apply Nat.le_of_mul_le_mul_right _ hbp
    rw [Nat.mul_right_comm, ← Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right n (Nat.div_mul_le_self q b)) he

theorem roof (k : ℕ) : k ≤ 4^(Nat.clog 4 k) := by
  rcases Nat.lt_or_ge 1 k with hk|hk
  · have h := quotient hk (by decide : 1 < 4) (Nat.lt_pow_self (by decide))
    rw [Nat.clog, ite_eq_left ⟨by decide,hk⟩]
    exact Nat.le_trans (Nat.le_mul_of_pos_left k h.1) h.2
  · exact hk.trans (Nat.one_le_pow _ _ (by decide))

def arithmetic (D U : ℕ) : Setup :=
  let C := channel D U
  ⟨C,D+382,2*U+1,width D U,charge D U,
    Nat.clog 4 (80*(C+1)),Nat.clog 4 (40*(C+(D+382)+1)),
    Nat.succ_pos _,Nat.succ_pos _,roof _,roof _,Nat.clog 4,roof⟩

theorem arithmetic_eq (D U : ℕ) : arithmetic D U = parameters D U := rfl


end Singmaster.Numerals.Setup
