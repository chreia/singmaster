module

public import Pascal.Cubic.Factorial
public import Pascal.Cubic.Ratios
public import Pascal.Cubic.MainTerm

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Real

def H (n m : ℝ) := n*log n - m*log m - (n-m)*log (n-m)
def B (n m : ℝ) := log (n-m) - log m
def A (n m : ℝ) := H n m / m

theorem A_lower {n m : ℝ} (hm : 0 < m) (hl : 2*m ≤ n) :
    B n m + 1 ≤ A n m := by
  have hp : 0 < n-m := by linarith
  have hn : 0 < n := by linarith
  have h := one_sub_inv_le_log_of_pos (show 0 < n/(n-m) by positivity)
  rw [log_div hn.ne' hp.ne', inv_div] at h
  field_simp at h
  rw [A, B, H]
  field_simp
  linarith

theorem B_nonneg {n m : ℝ} (hm : 0 < m) (hl : 2*m ≤ n) : 0 ≤ B n m :=
  sub_nonneg.mpr (log_le_log hm (by linarith))

theorem A_ge {n m : ℝ} (hm : 0 < m) (hl : 2*m ≤ n) : 1 ≤ A n m :=
  by linarith [A_lower hm hl, B_nonneg hm hl]

theorem H_homogeneous {x y c : ℝ} (hy : 0 < y) (h : y < x) (hc : 0 < c) :
    H (x*c) (y*c) = c * H x y := by
  have hx := hy.trans h
  have hd := sub_pos.mpr h
  rw [H, H, ← sub_mul, log_mul hx.ne' hc.ne', log_mul hy.ne' hc.ne',
    log_mul hd.ne' hc.ne']
  ring

theorem H_expand {n m r z : ℝ} (hm : 0 < m) (hl : 2*m ≤ n)
    (hr : r = m/(n-m)) (hz : |z| ≤ 1/2) :
    H n (m*(1+z)) = m * (A n m + B n m*z + (1+r)*mainTerm r z) := by
  have hd : 0 < n-m := by linarith
  have hr₀ : 0 < r := hr.symm ▸ div_pos hm hd
  have hr₁ : r ≤ 1 := by rw [hr, div_le_one hd]; linarith
  have ha : 0 < 1+z := by linarith [(abs_le.mp hz).1]
  have hb : 0 < 1+-r*z := by nlinarith [(abs_le.mp hz).2]
  have he : (n-m)*r = m := by rw [hr]; field_simp
  have hg : n - m*(1+z) = (n-m)*(1+-r*z) := by linear_combination z * he
  rw [mainTerm_eq hr₀ hr₁ hz, H, hg, log_mul hm.ne' ha.ne', log_mul hd.ne' hb.ne',
    A, H, B, L, L]
  rw [hr]
  field_simp
  ring

theorem log_binomial {n m : ℕ} (hm : m ≤ n) :
    log (n.choose m) = H n m + correction n - correction m - correction (n-m) := by
  have he := congrArg (fun a : ℕ => log a) (Nat.choose_mul_factorial_mul_factorial hm)
  have hc := Nat.choose_pos hm
  simp only [Nat.cast_mul] at he
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at he
  rw [H, correction, correction, correction, Nat.cast_sub hm]
  linarith

theorem log_equal {n m x y : ℕ} (hm : m ≤ n) (hy : y ≤ x) (he : x.choose y = n.choose m) :
    H x y - H n m + (correction x - correction n -
      (correction y - correction m) - (correction (x-y)-correction (n-m))) = 0 := by
  have h := congrArg (fun a : ℕ => log a) he
  change log (x.choose y) = log (n.choose m) at h
  rw [log_binomial hy, log_binomial hm] at h
  linarith

theorem H_relation {x y n m r z s T : ℝ} (hm : 0 < m) (hl : 2*m ≤ n) (hy : 0 < y)
    (hyx : y < x) (hr : r = m/(n-m)) (hz : |z| ≤ 1/2) (hs : 0 < 1+s)
    (hx : x*(1+s) = n) (hy' : y*(1+s) = m*(1+z)) (he : H x y - H n m + T = 0) :
    s = B n m / A n m * z + (1+r)/A n m *
      (mainTerm r z + 1/((1+r)*m) * ((1+s)*T)) := by
  have hA : 0 < A n m := lt_of_lt_of_le zero_lt_one (A_ge hm hl)
  have hD : 0 < n-m := by linarith
  have hp : 0 < r := by rw [hr]; positivity
  have h := H_homogeneous hy hyx hs
  rw [hx, hy', H_expand hm hl hr hz] at h
  have ha : H n m = m*A n m := by rw [A]; field_simp
  rw [ha] at he
  field_simp
  linear_combination -h - (1+s) * he

end Singmaster.Cubic

