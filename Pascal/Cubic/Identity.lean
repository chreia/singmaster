module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix

def j2 : ℝ := -(1/2)
def j3 (r : ℝ) := (1-r) / 6
def j4 (r : ℝ) := -(1-r+r^2) / 12
def j5 (r : ℝ) := (1-r+r^2-r^3) / 20
def j6 (r : ℝ) := -(1-r+r^2-r^3+r^4) / 30
def j7 (r : ℝ) := (1-r+r^2-r^3+r^4-r^5) / 42

def minor (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![j4 r, j3 r, j2^2, 0;
     j5 r, j4 r, 2*j2*j3 r, j2^2;
     j6 r, j5 r, 2*j2*j4 r+(j3 r)^2, 2*j2*j3 r;
     j7 r, j6 r, 2*j2*j5 r+2*j3 r*j4 r, 2*j2*j4 r+(j3 r)^2]

set_option maxHeartbeats 1800000 in
theorem minor_identity (r : ℝ) :
    32659200 * (minor r).det =
      4*r^8+6*r^7+26*r^6+12*r^5-33*r^4+12*r^3+26*r^2+6*r+4 := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply]
  norm_num [minor, Fin.succAbove, j2,j3,j4,j5,j6,j7]
  ring

theorem minor_bound {r : ℝ} (hr : 0 ≤ r) :
    (1 : ℝ) / 10^7 ≤ (minor r).det := by
  have h : 0 ≤ r^8 := by positivity
  have h' : 0 ≤ r^7 := by positivity
  have h'' : 0 ≤ r^5 := by positivity
  have h''' : 0 ≤ r^3 := by positivity
  linarith [minor_identity r, sq_nonneg (r^3-r), sq_nonneg (r^2)]

end Singmaster.Cubic


