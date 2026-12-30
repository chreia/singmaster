module

public import Pascal.Direction.LineSlope

/-!
# Exclusion of lines with bounded integer coefficients

Write d = a + b. A line with slope at most one forces the two primary
coordinates to differ by at most C d. The product comparison then costs
at most a factor two once x grows beyond a quadratic in d. Larger slopes
are handled by the divisibility estimate for adjacent pairs.
-/

@[expose] public section

namespace Singmaster.Directions

namespace Line

variable {u v w a b x y p q d C : ℕ}

/-- A telescoping estimate in the natural numbers. -/
theorem power_shift (hvu : v ≤ u) (h : u ≤ v+w) (n : ℕ) :
    u * u^n ≤ u * v^n + n*w*u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = u * (u * u^n) := by rw [pow_succ']
      _ ≤ (v+w) * (u * u^n) := Nat.mul_le_mul_right _ h
      _ = v * (u * u^n) + w * (u * u^n) := add_mul _ _ _
      _ ≤ v * (u * v^n + n*w*u^n) + w * (u * u^n) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = v * (u * v^n) + v * (n*w*u^n) + w * (u * u^n) := by rw [mul_add]
      _ ≤ v * (u * v^n) + u * (n*w*u^n) + w * (u * u^n) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hvu) _) _
      _ = _ := by ring

theorem power_double (hu : 0 < u) (hvu : v ≤ u) (h : u ≤ v+w)
    (hs : 2*(d*w) ≤ u) : u^d ≤ 2*v^d := by
  have h₁ := power_shift hvu h d
  have h₂ := Nat.mul_le_mul_right (u^d) hs
  rw [mul_assoc 2] at h₂
  apply Nat.le_of_mul_le_mul_left _ hu
  rw [mul_left_comm u 2]
  omega

theorem small_slope (ha : 0 < a) (hb : 0 < b) (h : Shift a b x y)
    (hp : 1 ≤ p) (hqp : q ≤ p) (h₁ : p*y ≤ q*x + C*(a+b)) :
    x < 2*((a+b)*((C+2)*(a+b))) := by
  obtain ⟨hx,hxy⟩ := h.range
  have hy : y ≤ x + C*(a+b) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_add]
    exact h₁.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hqp)
      (Nat.le_mul_of_pos_left _ hp))
  by_contra! he
  apply (h.lower hb).not_ge
  have hg : y+(a+b) ≤ x-b + (C+2)*(a+b) := by
    rw [add_mul C]
    omega
  calc
    _ ≤ 2*(x-b)^(a+b) :=
      power_double (by omega) (by omega) hg (he.trans (by omega))
    _ ≤ (2*(x-b))^a*(x-b)^b := by
      rw [pow_add, mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.le_self_pow ha.ne' _))
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

def exponent (C : ℕ) : ℕ := ((3*C+1)*(3*C)*5*3) + (2*(C+2)+2)

theorem quadratic_le (hd : 2 ≤ d) : 2*(d*((C+2)*d)) ≤ d^(exponent C) := by
  calc
    _ = (2*(C+2)) * d^2 := by ring
    _ ≤ d^(2*(C+2)) * d^2 :=
      Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hd _))
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)

theorem factorial_le (hd : 2 ≤ d) :
    (3*C*d).factorial ^ 5 ≤ (d^(exponent C))^(d/2) := by
  have h : 3*C*d ≤ d^(3*C+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hd _))
  calc
    _ ≤ ((3*C*d)^(3*C*d))^5 := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
    _ ≤ ((d^(3*C+1))^(3*C*d))^5 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _
    _ = d^(((3*C+1)*(3*C)*5)*d) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ d^(((3*C+1)*(3*C)*5)*(3*(d/2))) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
    _ ≤ _ := by
      rw [← mul_assoc _ 3, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem coordinate_le (hC : 1 ≤ C) (ha : 0 < a) (hb : 0 < b) (h : Shift a b x y)
    (hp : 1 ≤ p) (hp' : p ≤ C) (hq' : q ≤ C)
    (h₁ : p*y ≤ q*x + C*(a+b)) (h₂ : q*x ≤ p*y + C*(a+b)) :
    x ≤ (a+b)^(exponent C) := by
  have hd : 2 ≤ a+b := by omega
  rcases le_or_gt q p with hqp | hpq
  · exact (small_slope ha hb h hp hqp h₁).le.trans (quadratic_le hd)
  · exact (Nat.pow_le_pow_iff_left (show (a+b)/2 ≠ 0 by omega)).mp
      ((large_slope ha hb h hC hp hp' hq' hpq h₁ h₂).trans (factorial_le hd))

end Line

/-- No shift collision with a sufficiently large first coordinate can lie
within C times the shift size of a rational slope of bounded height. -/
theorem line_exclusion {C : ℕ} (hC : 1 ≤ C) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {a b x y p q : ℕ}, 0 < a → 0 < b → Shift a b x y →
      (a+b)^A < x → 1 ≤ p → p ≤ C → 1 ≤ q → q ≤ C →
      p*y ≤ q*x + C*(a+b) → q*x ≤ p*y + C*(a+b) → False := by
  refine ⟨Line.exponent C, by unfold Line.exponent; omega, ?_⟩
  intro a b x y p q ha hb h hx hp hp' _ hq' h₁ h₂
  exact hx.not_ge (Line.coordinate_le hC ha hb h hp hp' hq' h₁ h₂)

end Singmaster.Directions
