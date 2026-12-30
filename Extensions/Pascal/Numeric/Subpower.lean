module

public import Pascal.Numeric.Main

/-!
# An explicit gap bound for every fixed exponent

The window can start below the smaller lower index. If the desired bound
fails for a gap r, take the base to be the smaller of M and r^50. The same
carry argument then gives r^50 strictly below this base.
-/

@[expose] public section

namespace Singmaster.Numeric

variable {A B C X t N M n m : ℕ}

/-- A degree bound at a smaller base gives a gap at that base. -/
theorem power_gap_smaller_poly (hc : 0 < C) (h₁ : Left t N M) (h₂ : Left t n m)
    (hx : 2^((1000000*C)^21) ≤ X) (hXM : X ≤ M) (hm : M < m) (hN : N ≤ X^C) :
    (N-n+(m-M))^50 < X := by
  have hn := Carry.row_le h₁ h₂ hm
  have hnm := h₂.2
  have hu : ∀ i, X ≤ entries N M n m i := by
    intro i
    fin_cases i <;> simp [entries] <;> omega
  have hv : ∀ i, entries N M n m i ≤ X^C := by
    intro i
    fin_cases i <;> simp [entries] <;> omega
  obtain ⟨P,s,w⟩ := window_exists_poly hc hx hu hv
  exact gap_of_window_smaller h₁ h₂ hm w s (cancellation s) (fourier s (weight_pos s))

/-- The exponent can be multiplied by any positive integer B. -/
theorem power_gap_mul_poly (hc : 0 < C) (hb : 0 < B) (h₁ : Left t N M) (h₂ : Left t n m)
    (hx : (2^((1000000*(B*C))^21))^B ≤ M) (hm : M < m) (hN : N ≤ M^C) :
    (N-n+(m-M))^(50*B) < M := by
  let r := N-n+(m-M)
  let X := min M (r^50)
  by_contra! hbad
  have hX : M ≤ X^B := by
    change M ≤ r^(50*B) at hbad
    rw [pow_mul] at hbad
    unfold X
    rcases le_total M (r^50) with he|he
    · rw [min_eq_left he]
      exact Nat.le_self_pow hb.ne' M
    · rwa [min_eq_right he]
  have hx' : 2^((1000000*(B*C))^21) ≤ X :=
    (Nat.pow_le_pow_iff_left hb.ne').mp (hx.trans hX)
  have hN' : N ≤ X^(B*C) := by
    rw [pow_mul]
    exact hN.trans (Nat.pow_le_pow_left hX C)
  have hgap : r^50 < X :=
    power_gap_smaller_poly (Nat.mul_pos hb hc) h₁ h₂ hx' (min_le_left _ _) hm hN'
  exact hgap.not_ge (min_le_right _ _)

theorem power_gap_smaller (hc : 0 < C) (h₁ : Left t N M) (h₂ : Left t n m)
    (hx : 2^(2^(5000000*C)) ≤ X) (hXM : X ≤ M) (hm : M < m) (hN : N ≤ X^C) :
    (N-n+(m-M))^50 < X :=
  power_gap_smaller_poly hc h₁ h₂ ((polynomial_cutoff_le hc).trans hx) hXM hm hN

theorem power_gap_mul (hc : 0 < C) (hb : 0 < B) (h₁ : Left t N M) (h₂ : Left t n m)
    (hx : (2^(2^(5000000*(B*C))))^B ≤ M) (hm : M < m) (hN : N ≤ M^C) :
    (N-n+(m-M))^(50*B) < M :=
  power_gap_mul_poly hc hb h₁ h₂
    ((Nat.pow_le_pow_left (polynomial_cutoff_le (Nat.mul_pos hb hc)) B).trans hx) hm hN

/-- A single exponential in a polynomial of the two exponents suffices. -/
def subpowerThreshold (C A : ℕ) : ℕ :=
  let B := (A+49)/50
  (2^((1000000*(B*C))^21))^B

/-- A fixed row exponent and a fixed desired gap exponent suffice. -/
theorem subpower (hc : 0 < C) (ha : 0 < A) (h₁ : Left t N M) (h₂ : Left t n m)
    (hx : subpowerThreshold C A ≤ M) (hm : M < m) (hN : N ≤ M^C) :
    (N-n+(m-M))^A < M := by
  have hb : 0 < (A+49)/50 := by omega
  have he : A ≤ 50*((A+49)/50) := by omega
  exact (Nat.pow_le_pow_right (by omega : 0 < N-n+(m-M)) he).trans_lt
    (power_gap_mul_poly hc hb h₁ h₂ hx hm hN)

end Singmaster.Numeric
