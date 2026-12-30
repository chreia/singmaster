module

public import Pascal.Taylor.Pairs

/-!
# Spacing of the coefficient of order T

The larger reciprocal term determines the separation at order T.
The second reciprocal term may have either sign.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Finset Real

structure Setup (T j l H : ℕ) (Y a b B Q : ℝ) : Prop where
  large : 2 ≤ T
  jpos : 1 ≤ j
  lpos : 1 ≤ l
  jle : j ≤ T
  lle : l ≤ T
  qbig : 2^(32*T) ≤ Q
  qle : Q ≤ Y
  bbig : 2 ≤ B
  amp : B^(2*T) = |a|
  major : Q^100 ≤ |a|
  minor : |b| * Q^100 ≤ |a|
  freq : |a| * Q^2 ≤ Y^T
  lower : Y ≤ 2*H*B
  upper : H*B ≤ Y

variable {T j l H n m : ℕ} {Y a b B Q : ℝ}

theorem ratio {Y : ℝ} (hY : 0 < Y)
    (hn : Y/2 ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 4*Y) :
    1/4 ≤ Y/n ∧ Y/n ≤ 2 := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  rw [le_div_iff₀ hn₀, div_le_iff₀ hn₀]
  constructor <;> linarith

theorem component_abs (hT : 2 ≤ T) (hj : 1 ≤ j) (hle : j ≤ T)
    (hY : 0 < Y) (hn : Y/2 ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 4*Y)
    (hm : Y/2 ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 4*Y) :
    |component Y j T n - component Y j T m| ≤ 2^(32*T) := by
  have hbound (x : ℕ) (hx : Y/2 ≤ (x:ℝ)) (hx' : (x:ℝ) ≤ 4*Y) :
      |component Y j T x| ≤ 2^(4*T) := by
    rw [abs_of_nonneg (show 0 ≤ component Y j T x by unfold component; positivity)]
    apply (mul_le_mul (coeff_bounds hj T).2
      (pow_le_pow_left₀ (by positivity) (ratio hY hx hx').2 (j+T))
      (by positivity) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply ((abs_sub _ _).trans (add_le_add (hbound n hn hn') (hbound m hm hm'))).trans
  rw [← mul_two, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem step {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    y^r * (x-y) ≤ y * (x^r-y^r) := by
  have hx : 0 ≤ x := hy.trans h
  have he : y^r * x ≤ y*x^r := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [pow_succ,pow_succ]
    calc
      _ ≤ x^r*y*x := by gcongr
      _ = _ := by ring
  linarith

private theorem lower_ord (hT : 2 ≤ T) (hj : 1 ≤ j) (hle : j ≤ T)
    (hY : 0 < Y) (hQ : 0 < Q) (hn : Y/2 ≤ (n:ℝ)) (hm' : (m:ℝ) ≤ 4*Y)
    (h : Y/Q < (m:ℝ) - n) :
    1/(2^(32*T)*Q) ≤ component Y j T n - component Y j T m := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hnm : (n:ℝ) < m := by linarith [show 0 < Y/Q by positivity]
  have hm₀ := hn₀.trans hnm
  have hy : 0 < Y/m := by positivity
  have hx := div_le_div_of_nonneg_left hY.le hn₀ hnm.le
  have hh : (Y/m)/(4*Q) ≤ Y/n - Y/m := by
    have hh' : (n:ℝ)/(4*Q) ≤ (m:ℝ)-n :=
      (show (n:ℝ)/(4*Q) ≤ Y/Q by field_simp; linarith).trans h.le
    calc
      _ = (Y/m/n)*((n:ℝ)/(4*Q)) := by field_simp
      _ ≤ (Y/m/n)*((m:ℝ)-n) := by gcongr
      _ = _ := by field_simp
  have hp : (Y/m)^(j+T)/(4*Q) ≤ (Y/n)^(j+T)-(Y/m)^(j+T) := by
    apply le_of_mul_le_mul_left _ hy
    calc
      _ = (Y/m)^(j+T) * ((Y/m)/(4*Q)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity)).trans
        (step hy.le hx (by omega))
  unfold component
  rw [← mul_sub]
  calc
    _ ≤ 1/(4^(j+T+1)*Q) := by
      have hs : (4:ℝ)^(j+T+1) ≤ 2^(32*T) := by
        rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    _ = (1/4)^(j+T)/(4*Q) := by rw [one_div_pow,pow_succ]; ring
    _ ≤ (Y/m)^(j+T)/(4*Q) := by
      have := (ratio hY (hn.trans hnm.le) hm').1
      gcongr
    _ ≤ _ := hp.trans (le_mul_of_one_le_left (sub_nonneg.mpr
      (pow_le_pow_left₀ hy.le hx (j+T))) (coeff_bounds hj T).1)

theorem lower_abs (hT : 2 ≤ T) (hj : 1 ≤ j) (hle : j ≤ T)
    (hY : 0 < Y) (hQ : 0 < Q) (hn : Y/2 ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 4*Y)
    (hm : Y/2 ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 4*Y)
    (h : Y/Q < |(n:ℝ) - m|) :
    1/(2^(32*T)*Q) ≤ |component Y j T n - component Y j T m| := by
  rcases lt_abs.mp h with h|h
  · rw [abs_sub_comm]
    exact (lower_ord hT hj hle hY hQ hm hn' h).trans (le_abs_self _)
  · exact (lower_ord hT hj hle hY hQ hn hm' (by linarith)).trans (le_abs_self _)

end Singmaster.Taylor
