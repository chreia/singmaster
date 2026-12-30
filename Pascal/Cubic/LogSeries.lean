module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Real Finset

def L (u : ℝ) : ℝ := (1+u) * log (1+u) - u

theorem hasLog {u : ℝ} (hu : |u| < 1) :
    HasSum (fun k : ℕ => (-1:ℝ)^k * u^(k+1) / (k+1)) (log (1+u)) := by
  have h := (hasSum_pow_div_log_of_abs_lt_one (x:=-u) (by rwa [abs_neg])).neg
  simp only [sub_neg_eq_add, neg_neg] at h
  convert h using 1
  ext k
  rw [show -u = -1*u by ring, mul_pow, pow_succ (-1:ℝ)]
  ring

theorem hasLog₂ {u : ℝ} (hu : |u| < 1) :
    HasSum (fun k : ℕ => (-1:ℝ)^k * u^(k+2) / (k+2)) (u - log (1+u)) := by
  have h := ((hasSum_nat_add_iff' 1).mpr (hasLog hu)).neg
  simp only [sum_range_one, Nat.cast_zero, zero_add, pow_zero, one_mul, pow_one, div_one,
    neg_sub] at h
  convert h using 1
  ext k
  rw [pow_succ (-1:ℝ)]
  push_cast
  ring

theorem hasL {u : ℝ} (hu : |u| < 1) :
    HasSum (fun k : ℕ => (-1:ℝ)^k * u^(k+2) / ((k+1)*(k+2))) (L u) := by
  have h := ((hasLog hu).mul_left u).sub (hasLog₂ hu)
  convert h using 1
  · ext k
    field_simp
    ring
  · unfold L
    ring

def g (d : ℝ) : ℝ := d * (log (d+1) - log d)

def kc (D d : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => D * (log (d+1)-log d - 1/(d+1))
  | k+2 => (-1:ℝ)^k * (d*((D/d)^(k+2)-(D/(d+1))^(k+2))/(k+2) -
    D*((D/d)^(k+1)-(D/(d+1))^(k+1))/(k+1))

theorem hasK {D d t : ℝ} (hD : 0 < D) (hd : D ≤ d) (ht : |t| < 1) :
    HasSum (fun k => kc D d k * t^k) (g (d + D*t) - g d) := by
  have hd₀ := lt_of_lt_of_le hD hd
  have h₁ : 0 < d+1 := by linarith
  have aux (q : ℝ) (hq : D ≤ q) : |D/q*t| < 1 := by
    have hq₀ := lt_of_lt_of_le hD hq
    rw [abs_mul, abs_of_pos (show 0 < D/q by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hq₀).mpr hq)).trans_lt ht
  have hx := aux d hd
  have hy := aux (d+1) (by linarith)
  have h := (((hasLog₂ hx).sub (hasLog₂ hy)).mul_left d).add
    (((hasLog hy).sub (hasLog hx)).mul_left (D*t))
  rw [← hasSum_nat_add_iff' 2]
  convert h using 1
  · ext k
    simp only [kc, mul_pow]
    ring
  · have hl (q : ℝ) (hq : D ≤ q) : log (1 + D/q*t) = log (q + D*t) - log q := by
      have hq₀ := lt_of_lt_of_le hD hq
      have hp : 0 < q + D*t := by nlinarith [(abs_lt.mp ht).1]
      rw [show 1+D/q*t = (q+D*t)/q by field_simp, log_div hp.ne' hq₀.ne']
    rw [hl d hd, hl (d+1) (by linarith)]
    simp only [sum_range_succ, sum_range_zero, zero_add, kc, zero_mul, pow_one, g]
    rw [show d + D*t + 1 = d+1+D*t by ring]
    field_simp
    ring

end Singmaster.Cubic

