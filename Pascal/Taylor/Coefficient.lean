module

public import Pascal.Taylor.Spacing

/-!
# The useful coordinate is separated on the Taylor scale

The shift length is H and B measures the ratio between the interval
and the short shift. At degree T the product of the coefficient
separation and H^T is large on all distant pairs.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Finset Real

variable {T j l H n m : ℕ} {Y a b B Q : ℝ}

namespace Setup

variable (h : Setup T j l H Y a b B Q)
include h

theorem q4 : 4 ≤ Q := by
  have := h.large
  exact (show (4:ℝ) = 2^2 by norm_num).le.trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ 32*T by omega)).trans h.qbig)

theorem q : 0 < Q := by linarith [h.q4]
theorem y : 0 < Y := h.q.trans_le h.qle
theorem bp : 0 < B := by linarith [h.bbig]

theorem hp : 0 < H := by
  by_contra! hH
  have hl := h.lower
  rw [show H=0 by omega, Nat.cast_zero, mul_zero, zero_mul] at hl
  exact h.y.not_ge hl

theorem ab : |b| ≤ |a| :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀
    (show (1:ℝ) ≤ Q by linarith [h.q4]) (n := 100))).trans h.minor

theorem perturbation {z w : ℝ}
    (hz : 1/(Q^2) ≤ |z|) (hz' : |z| ≤ Q) (hw : |w| ≤ Q) :
    |a| / Q^3 ≤ |a*z+b*w| ∧ 2 * |a*z+b*w| ≤ |a| * Q^2 := by
  have hq := h.q
  have hq₁ : 1 ≤ Q := by linarith [h.q4]
  have hw' : |b*w| ≤ |a| / Q^3 := by
    rw [abs_mul, le_div_iff₀ (by positivity),mul_assoc]
    refine le_trans ?_ h.minor
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ Q * Q^3 := by gcongr
      _ = Q^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hq₁ (by decide)
  have hz₀ : 2 * (|a| / Q^3) ≤ |a*z| := by
    rw [abs_mul]
    calc
      _ = |a| * (2/Q^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((show 2/Q^3 ≤ 1/Q^2 by
        field_simp; linarith [h.q4]).trans hz) (abs_nonneg _)
  constructor
  · have ht := abs_sub_abs_le_abs_sub (a*z) (-(b*w))
    rw [abs_neg,sub_neg_eq_add] at ht
    linarith only [hw',hz₀,ht]
  · calc
      _ ≤ 2 * (|a| * Q + |a| * Q) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
        rw [abs_mul,abs_mul]
        exact add_le_add (by gcongr) (mul_le_mul h.ab hw (abs_nonneg _) (abs_nonneg _))
      _ = |a| * (4*Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_mul_of_nonneg_right h.q4 hq.le) (abs_nonneg _)

theorem shift_amp : Q * Y^T ≤ (H:ℝ)^T * (|a| / Q^3) := by
  have hq := h.q
  have hb := h.bp
  have hq₁ : 1 ≤ Q := by linarith [h.q4]
  have hb' : Q^5 ≤ B^T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul,← pow_mul,Nat.mul_comm T 2,h.amp]
    exact (pow_le_pow_right₀ hq₁ (show 5*2 ≤ 100 by decide)).trans h.major
  have hc : Q^4 * 2^T ≤ B^T := by
    have hsmall : (2:ℝ)^T ≤ Q :=
      (pow_le_pow_right₀ (by norm_num) (show T ≤ 32*T by omega)).trans h.qbig
    exact ((mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ Q^4)).trans_eq
      (show Q^4*Q = Q^5 by ring)).trans hb'
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ Q * (2*(H:ℝ)*B)^T * Q^3 := by have := h.y; have := h.lower; gcongr
    _ = (H:ℝ)^T * (Q^4 * 2^T * B^T) := by rw [mul_pow,mul_pow]; ring
    _ ≤ (H:ℝ)^T * (B^T * B^T) := by gcongr
    _ = _ := by rw [← pow_add,← two_mul,h.amp]

theorem difference (hn : Y/2 ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 4*Y)
    (hm : Y/2 ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 4*Y) (hne : Y/Q < |(n:ℝ)-m|) :
    |alpha Y a b j l n T - alpha Y a b j l m T| ≤ 1/2 ∧
      Q ≤ (H:ℝ)^T * |alpha Y a b j l n T - alpha Y a b j l m T| := by
  have hy := h.y
  have hq := h.q
  have hc := h.perturbation ((show 1/Q^2 ≤ 1/(2^(32*T)*Q) by
    rw [sq]
    gcongr
    exact h.qbig).trans (lower_abs h.large h.jpos h.jle hy hq hn hn' hm hm' hne))
    ((component_abs h.large h.jpos h.jle hy hn hn' hm hm').trans h.qbig)
    ((component_abs h.large h.lpos h.lle hy hn hn' hm hm').trans h.qbig)
  rw [alpha,alpha,← sub_div,← mul_sub,add_sub_add_comm,← mul_sub,← mul_sub,
    abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,abs_of_pos hy]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm _ 2]
    exact hc.2.trans h.freq
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact h.shift_amp.trans (mul_le_mul_of_nonneg_left hc.1 (by positivity))

end Setup

end Singmaster.Taylor
