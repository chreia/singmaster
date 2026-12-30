module

public import Pascal.Direction.LineFactorial
public import Pascal.Direction.Limit

/-!
# Slopes with numerator larger than denominator

If the slope is close to q/p with 0 < p < q, then every adjacent pair of
factors on the left contains at least one term that cannot line up with either
of the two intervals on the right. The factorial estimates bound their product.
-/

@[expose] public section

namespace Singmaster.Directions.Line

open Nat

variable {a b x y p q C : ℕ}

theorem gcd_small {z w e t : ℕ} (hn : ¬ q ∣ e*z)
    (h₁ : e*z ≤ q*w + t) (h₂ : q*w ≤ e*z + t) :
    z.gcd w ∣ t.factorial := by
  have hz : z.gcd w ∣ e*z := dvd_mul_of_dvd_right (Nat.gcd_dvd_left z w) _
  have hw : z.gcd w ∣ q*w := dvd_mul_of_dvd_right (Nat.gcd_dvd_right z w) _
  have hne : e*z ≠ q*w := fun h => hn (h.symm ▸ Nat.dvd_mul_right _ _)
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Nat.dvd_sub hw hz).trans (Nat.dvd_factorial (by omega) (by omega))
  · exact (Nat.dvd_sub hz hw).trans (Nat.dvd_factorial (by omega) (by omega))

theorem gap_high (hp : p ≤ C) (hq : q ≤ C)
    (h₁ : p*y ≤ q*x + C*(a+b)) (h₂ : q*x ≤ p*y + C*(a+b))
    {j i : ℕ} (hj : j < a+b) (hi : i < a)
    (hn : ¬ q ∣ p*(y+1+j)) :
    (y+1+j).gcd (x+y+1+i) ∣ (3*C*(a+b)).factorial := by
  have hn' : ¬ q ∣ (p+q)*(y+1+j) := by
    rw [add_mul, ← Nat.dvd_add_iff_left (Nat.dvd_mul_right q _)]
    exact hn
  have hpj := Nat.mul_le_mul hp (show 1+j ≤ a+b by omega)
  have hqj := Nat.mul_le_mul hq (show 1+j ≤ a+b by omega)
  have hqi := Nat.mul_le_mul hq (show 1+i ≤ a+b by omega)
  apply gcd_small hn'
  all_goals
    rw [Nat.add_assoc y, Nat.add_assoc (x+y), add_mul, mul_add p y, mul_add q y,
      mul_add q (x+y), mul_add q x, mul_assoc 3]
    omega

theorem gap_low (hp : p ≤ C) (hq : q ≤ C)
    (h₁ : p*y ≤ q*x + C*(a+b)) (h₂ : q*x ≤ p*y + C*(a+b)) (hx : b < x)
    {j i : ℕ} (hj : j < a+b) (hi : i < b)
    (hn : ¬ q ∣ p*(y+1+j)) :
    (y+1+j).gcd (x-b+1+i) ∣ (3*C*(a+b)).factorial := by
  have hpj := Nat.mul_le_mul hp (show 1+j ≤ a+b by omega)
  have hqd := Nat.mul_le_mul_right (a+b) hq
  have hl := Nat.mul_le_mul_left q (show x-b+1+i ≤ x by omega)
  have hr := Nat.mul_le_mul_left q (show x ≤ x-b+1+i+(a+b) by omega)
  rw [mul_add q (x-b+1+i)] at hr
  apply gcd_small hn <;> rw [Nat.add_assoc y, mul_add p, mul_assoc 3] <;> omega

theorem term_bound (ha : 0 < a) (hb : 0 < b) (h : Shift a b x y) (hC : 1 ≤ C)
    (hp : p ≤ C) (hq : q ≤ C)
    (h₁ : p*y ≤ q*x + C*(a+b)) (h₂ : q*x ≤ p*y + C*(a+b))
    {j : ℕ} (hj : j < a+b) (hn : ¬ q ∣ p*(y+1+j)) :
    y+1+j ∣ (3*C*(a+b)).factorial ^ 4 := by
  have hbx := h.range.1
  have hd : a+b ≤ 3*C*(a+b) := Nat.le_mul_of_pos_left _ (by omega)
  have he := h.factors
  have hx' : x.descFactorial b = (x-b+1).ascFactorial b := by
    simpa only [Nat.sub_add_cancel hbx.le] using Nat.add_descFactorial_eq_ascFactorial (x-b) b
  rw [add_descFactorial_eq_ascFactorial, add_descFactorial_eq_ascFactorial, hx'] at he
  have hv : y+1+j ∣ (x+y+1).ascFactorial a * (x-b+1).ascFactorial b := by
    rw [← he]
    exact term_dvd hj
  have hl := gcd_interval (by omega) hb hv
    (fun i hi => gap_low hp hq h₁ h₂ hbx hj hi hn)
  rw [mul_right_comm] at hl
  have ht := gcd_interval (by omega) ha hl
    (fun i hi => gap_high hp hq h₁ h₂ hj hi hn)
  apply ht.trans
  have hda := factorial_dvd_factorial (show a-1 ≤ 3*C*(a+b) by omega)
  have hdb := factorial_dvd_factorial (show b-1 ≤ 3*C*(a+b) by omega)
  convert Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (Nat.mul_dvd_mul dvd_rfl hdb)) hda using 1
  ring

theorem large_slope (ha : 0 < a) (hb : 0 < b) (h : Shift a b x y) (hC : 1 ≤ C)
    (hp : 1 ≤ p) (hp' : p ≤ C) (hq : q ≤ C) (hpq : p < q)
    (h₁ : p*y ≤ q*x + C*(a+b)) (h₂ : q*x ≤ p*y + C*(a+b)) :
    x^((a+b)/2) ≤ (3*C*(a+b)).factorial ^ 5 := by
  have hd : a+b ≤ 3*C*(a+b) := Nat.le_mul_of_pos_left _ (by omega)
  have hxy := h.range.2
  refine (Nat.pow_le_pow_left (show x ≤ y+1 by omega) _).trans ?_
  rw [pow_succ _ 4]
  refine le_trans (half_interval (by omega) (by omega) (pow_pos (factorial_pos (3*C*(a+b))) 4) ?_) ?_
  · intro i hi
    by_cases he : q ∣ p*(y+1+i)
    · right
      apply term_bound ha hb h hC hp' hq h₁ h₂ hi
      intro he'
      rw [← Nat.add_assoc, Nat.mul_succ, ← Nat.dvd_add_iff_right he] at he'
      exact hpq.not_ge (Nat.le_of_dvd hp he')
    · exact Or.inl (term_bound ha hb h hC hp' hq h₁ h₂ (by omega) he)
  · exact Nat.mul_le_mul_left _ (factorial_le (by omega))

end Singmaster.Directions.Line
