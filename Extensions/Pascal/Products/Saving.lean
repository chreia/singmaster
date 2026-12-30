module

public import Pascal.Products.WeightedHeight
public import Pascal.Products.Window

/-!
# Integral height saving for the repeated ordinary blocks

All comparisons use powers of the common binomial value. In particular
the first block is smaller than the second block's guaranteed divisor
by a factor whose thirtieth power is at least t^(7T).
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {L k u J C D a S H x t : ℕ}

theorem compare_power {p d z q v : ℕ} (hp : 0 < p) (hH : 0 < H)
    (hx : x^p ≤ (H^z)^d) (hu : z*d*q ≤ v*p) :
    x^q ≤ H^v := by
  apply (Nat.pow_le_pow_iff_left hp.ne').mp
  rw [pow_right_comm x, ← pow_mul H]
  apply (Nat.pow_le_pow_left hx _).trans
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hH (by rwa [← Nat.mul_assoc])

theorem first_exponents (hD : 0 < D) (ha : 6*D ≤ a) :
    (a+1) * firstCut L u D S * 3 ≤ (3*D-1)*(L*u)*(S*a) := by
  have h₂ := Nat.sub_add_cancel (show 1 ≤ 2*D by omega)
  have h₃ := Nat.sub_add_cancel (show 1 ≤ 3*D by omega)
  have he : (a+1)*(2*D-1)*3 ≤ (3*D-1)*a*2 := by
    have h₂' := congrArg (fun i => i*a) h₂
    have h₃' := congrArg (fun i => i*a) h₃
    linarith only [ha, h₂, h₂', h₃']
  have h := Nat.mul_le_mul_right ((L*u)*S) he
  have hc := Nat.mul_le_mul_left ((a+1)*3) (Nat.div_mul_le_self ((2*D-1)*(L*u)*S) 2)
  unfold firstCut
  linarith only [h, hc]

theorem first_height (hD : 0 < D) (ha : 6*D ≤ a) (hS : 0 < S) (ht : 0 < t)
    (hx : x^(S*a) ≤ (t^(a+1))^firstCut L u D S) :
    x^3 ≤ t^((3*D-1)*(L*u)) :=
  compare_power (Nat.mul_pos hS (by omega)) ht hx (first_exponents hD ha)

theorem second_height (ha : 0 < a) (hS : 0 < S) (ht : 0 < t)
    (hx : x^(S*a) ≤ (t^(a+1))^(S * exponent L k u J D + (C+2)*(L*u)*S)) :
    x ≤ t^(2*(D+C+2)*(L*u)) := by
  have he : S * exponent L k u J D + (C+2)*(L*u)*S ≤ (D+C+2)*(L*u)*S := by
    have h := Nat.mul_le_mul_left S
      (Budget.exponent_upper (N := L) (k := k) (t := u) (J := J) (D := D))
    linarith only [h]
  have ha' : a+1 ≤ 2*a := by omega
  have hh := Nat.mul_le_mul ha' he
  have hu : (a+1)*(S * exponent L k u J D + (C+2)*(L*u)*S)*1 ≤
      2*(D+C+2)*(L*u)*(S*a) := by linarith only [hh]
  simpa only [pow_one] using compare_power (Nat.mul_pos hS ha) ht hx hu

/-- The quotient of the guaranteed divisor by the largest first entry
has thirtieth power at least t^(7Lu). -/
theorem height_saving (b : Budget L k u J C D) (ht : 0 < t)
    (hx : x^3 ≤ t^((3*D-1)*(L*u))) :
    x^30 * t^(7*(L*u)) ≤ (t^(exponent L k u J D - J))^30 := by
  have h := b.exponent_lower
  have he := Nat.sub_add_cancel (show 1 ≤ 3*D by have := b.divisor; omega)
  have hf := congrArg (fun i => i*(L*u)) he
  have hs : (3*D-1)*(L*u)*10 + 7*(L*u) ≤ (exponent L k u J D-J)*30 := by
    linarith only [h, hf]
  rw [show 30 = 3*10 by decide, pow_mul x]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx 10)).trans
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right ht hs

end Singmaster.Products
