module

public import Pascal.Fractions.Align
public import Pascal.Counts

/-!
# Displacement on a binomial level
-/

@[expose] public section

namespace Singmaster.Fractions

variable {t n m N M a b d : ℕ}

theorem choose_mono (hle : m ≤ M) (hN : 2*M ≤ N) : N.choose m ≤ N.choose M := by
  induction M, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ M _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_strict (hlt : m < M) (hN : 2*M ≤ N) : N.choose m < N.choose M := by
  apply lt_of_lt_of_le _ (choose_mono hlt hN)
  apply Nat.lt_of_mul_lt_mul_right (a:=m+1)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))

theorem row_order (h : Left t n m) (H : Left t N M) (hk : m < M) : N < n := by
  by_contra! he
  have hc := (Nat.choose_le_choose m he).trans_lt (choose_strict hk H.2)
  rw [h.1.2.2,H.1.2.2] at hc
  exact lt_irrefl _ hc

theorem col_order (h : Left t n m) (H : Left t N M) (hn : n ≤ N) : M ≤ m :=
  le_of_not_gt fun hh => hn.not_gt (row_order h H hh)

/-- Clear the factorials of two equal binomial coefficients. -/
theorem clear_factorials (h : Left t n m) (h' : Left t N M)
    (hn : n+a=N) (hm : M+b=m) :
    (N-M).descFactorial (a+b) = N.descFactorial a * m.descFactorial b := by
  have hm' := h.1.2.1
  have hN := h'.1.2.1
  have ht' : 0 < t := by rw [← h.1.2.2]; exact Nat.choose_pos hm'.le
  have e : n.factorial * N.descFactorial a = N.factorial := by
    rw [show n = N-a by omega]
    exact Nat.factorial_mul_descFactorial (by omega)
  have e' : M.factorial * m.descFactorial b = m.factorial := by
    rw [show M = m-b by omega]
    exact Nat.factorial_mul_descFactorial (by omega)
  have f : (n-m).factorial * (N-M).descFactorial (a+b) = (N-M).factorial := by
    rw [show n-m = (N-M)-(a+b) by omega]
    exact Nat.factorial_mul_descFactorial (by omega)
  apply Nat.eq_of_mul_eq_mul_left
    (show 0 < t * M.factorial * (n-m).factorial from
      Nat.mul_pos (Nat.mul_pos ht' (Nat.factorial_pos _)) (Nat.factorial_pos _))
  calc
    _ = t * M.factorial * (N-M).factorial := by rw [mul_assoc, f]
    _ = N.factorial := by rw [← h'.1.2.2, Nat.choose_mul_factorial_mul_factorial hN.le]
    _ = n.factorial * N.descFactorial a := e.symm
    _ = t * m.factorial * (n-m).factorial * N.descFactorial a := by
      rw [← h.1.2.2, Nat.choose_mul_factorial_mul_factorial hm'.le]
    _ = _ := by rw [← e']; ring

/-- No analytic estimate is used for this gap. -/
theorem separation (h : Left t n m) (H : Left t N M)
    (hn : n ≤ N) (hd : d = N+m-(n+M)) (hsmall : 2^100000*d ≤ m) :
    d^2 < n := by
  have hc := col_order h H hn
  have hm := h.1.1
  have h2 := h.2
  have hd' : d ≤ m := by simpa using scale_down (by decide : 0 ≤ 100000) hsmall
  by_cases h0 : d = 0
  · rw [h0]; simp; omega
  have he := clear_factorials (a:=N-n) (b:=m-M)
    h H (by omega) (by omega)
  have hh : n-m+d = N-M := by omega
  have Hdiv : (n-m+d).choose d ∣ (n+(N-n)).descFactorial (N-n) * m.descFactorial (m-M) := by
    rw [Nat.add_sub_of_le hn, ← he, hh, show N-n+(m-M) = d by omega,
      Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_left _ _
  have hgap := below_sqrt (show n = n-m+m by omega) hd' (by omega)
    (by omega) (by omega) (by omega) (hsmall.trans (by omega)) Hdiv
  omega

end Singmaster.Fractions

#print axioms Singmaster.Fractions.separation
