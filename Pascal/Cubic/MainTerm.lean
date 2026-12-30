module

public import Pascal.Cubic.LogSeries
public import Pascal.Cubic.Series

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Finset
open scoped Matrix.Norms.Operator

def coeff (r : ℝ) (k : ℕ) : ℝ :=
  -((-1:ℝ)^k + r^(k+1)) / ((1+r)*(k+1)*(k+2))

theorem coeff_bdd {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : Bdd (coeff r) := by
  intro k
  have h : r^(k+1) ≤ 1 := pow_le_one₀ hr hr'
  rw [coeff, abs_div, abs_neg, abs_of_pos (show 0 < (1+r)*(k+1:ℝ)*(k+2) by positivity),
      div_le_one (by positivity)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (show 0 ≤ r^(k+1) by positivity)]
  have h' : (1:ℝ)*1*2 ≤ (1+r)*(k+1:ℝ)*(k+2) := by gcongr <;> simp [hr]
  linarith

def mainTerm {E : Type} [NormedRing E] [NormedAlgebra ℝ E] (r : ℝ) (v : E) : E :=
  series (coeff r) v * v^2

theorem mainTerm_eq {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1/2) :
    mainTerm r z = -(L z + L (-r*z) / r) / (1+r) := by
  have h : |-r*z| < 1 := by
    rw [abs_mul, abs_neg, abs_of_pos hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans_lt (by linarith)
  apply HasSum.unique ((series_sum (coeff_bdd hr.le hr') (v:=z) hz).mul_right (z^2))
  have H := (((hasL (by exact show |z| < 1 by linarith)).add ((hasL h).div_const r)).neg).div_const (1+r)
  convert H using 1
  ext k
  simp only [smul_eq_mul, coeff, mul_pow]
  rw [show (-r)^(k+2) = (-1:ℝ)^k * r^(k+2) by
    rw [show -r = -1*r by ring, mul_pow, pow_add]
    ring]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow (-1:ℝ) (-1), neg_mul_neg, one_mul, one_pow]
  field_simp
  ring

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [NormOneClass E] [CompleteSpace E]

theorem mainTerm_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {z : E} (hz : ‖z‖ ≤ 1/256) : ‖mainTerm r z‖ ≤ 1/32768 := by
  refine (norm_mul_le _ _).trans ?_
  have hq := series_bound (coeff_bdd hr hr') (show ‖z‖ ≤ 1/2 by linarith)
  refine (mul_le_mul hq ((norm_pow_le z 2).trans (pow_le_pow_left₀
    (norm_nonneg _) hz 2)) (norm_nonneg _) (by norm_num)).trans ?_
  norm_num

theorem mainTerm_change {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {z y : E} (hz : ‖z‖ ≤ 1/256) (hy : ‖y‖ ≤ 1/256) :
    ‖mainTerm r z - mainTerm r y‖ ≤ 10 * ‖z-y‖ := by
  have hc := coeff_bdd hr hr'
  have h₁ : ‖z‖ ≤ 1/4 := by linarith
  have h₂ : ‖y‖ ≤ 1/2 := by linarith
  have h₃ : ‖z^2‖ ≤ 1 :=
    (norm_pow_le z 2).trans (pow_le_one₀ (norm_nonneg _) (by linarith))
  rw [mainTerm, mainTerm, show series (coeff r) z * z^2 - series (coeff r) y * y^2 =
    (series (coeff r) z - series (coeff r) y) * z^2 + series (coeff r) y*(z^2-y^2) by
      rw [sub_mul, mul_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (series_change hc h₁ h₂) h₃
      (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul (series_bound hc h₂) (pow_change h₁ h₂ 2)
      (norm_nonneg _) (by norm_num)))).trans ?_)
  exact le_of_eq (by ring)

end Singmaster.Cubic


