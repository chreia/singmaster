module

public import Pascal.Cubic.JetDet
public import Pascal.Cubic.Contraction

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix
open scoped Matrix.Norms.Operator

set_option exponentiation.threshold 2048

structure Close (a b : Mat) (d : ℝ) : Prop where
  left : ‖a‖ ≤ 1
  right : ‖b‖ ≤ 1
  delta : ‖a-b‖ ≤ d

namespace Close

variable {x x' y y' : Mat} {d e : ℝ}

theorem mono (hx : Close x x' d) (h : d ≤ e) : Close x x' e :=
  ⟨hx.left,hx.right,hx.delta.trans h⟩

theorem mul (hx : Close x x' d) (hy : Close y y' e) : Close (x*y) (x'*y') (d+e) where
  left := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx.left).trans hy.left)
  right := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx.right).trans hy.right)
  delta := by
    rw [show x*y-x'*y' = (x-x')*y+x'*(y-y') by rw [sub_mul, mul_sub]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy.left).trans hx.delta)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx.right).trans hy.delta)

theorem column (hd : 0 ≤ d) (hx : Close x x' d) (hy : Close y y' d) (i : Idx) :
    Close (cols x y i) (cols x' y' i) (3*d) := by
  have h₂ := hx.mul hx
  have h₃ := hy.mul hy
  rw [← sq] at h₂ h₃
  rw [← sq] at h₂ h₃
  fin_cases i
  · change Close (1 : Mat) 1 _
    exact ⟨norm_one.le, norm_one.le, by simp [hd]⟩
  · exact hx.mono (by linarith)
  · exact h₂.mono (by linarith)
  · change Close (x^3) (x'^3) _
    rw [pow_succ x 2, pow_succ x' 2]
    exact (h₂.mul hx).mono (by linarith)
  · exact hy.mono (by linarith)
  · exact (hx.mul hy).mono (by linarith)
  · exact h₃.mono (by linarith)
  · exact (hx.mul h₃).mono (by linarith)

end Close


theorem jets_nz {x y : Mat} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : Close x (shift 1) (1/2^390)) (hy : Close y (mainTerm r (shift 1)) (1/2^390)) :
    (jets x y).det ≠ 0 := by
  let F := mainTerm r (shift 1)
  have h := Close.column (by norm_num) hx hy
  have h₁ (i j : Idx) : |jets x y i j| ≤ 1 :=
    (norm_apply_le_linfty_opNorm _ _ _).trans (h j).left
  have h₂ (i j : Idx) : |jets (shift 1) F i j| ≤ 1 :=
    (norm_apply_le_linfty_opNorm _ _ _).trans (h j).right
  have h₃ (i j : Idx) : |jets x y i j - jets (shift 1) F i j| ≤ 3*(1/2^390) :=
    (norm_apply_le_linfty_opNorm _ _ _).trans (h j).delta
  have hd := det_change _ _ le_rfl (by norm_num) h₁ h₂ h₃
  have he : 4096^28 * (jets (shift 1) F).det = (minor r).det := jets_det hr hr'
  intro hb
  rw [hb, zero_sub, abs_neg] at hd
  have h₄ := (le_abs_self _).trans hd
  have h₅ := (minor_bound hr).trans
    (he.symm.le.trans (mul_le_mul_of_nonneg_left h₄ (by norm_num)))
  norm_num [Idx, Nat.factorial] at h₅

theorem curve_nz (C : Curve) {z s : Vec} (hz : Function.Injective z)
    (hz₀ : ‖z‖ ≤ 1/2^400) (hs : ‖s‖ ≤ 1/16) (he : s = C.step z s) :
    (evalM (cols z (C.out z s))).det ≠ 0 := by
  have hz₁ := hz₀.trans (show (1:ℝ)/2^400 ≤ 1/512 by norm_num)
  have hz₂ := hz₁.trans (show (1:ℝ)/512 ≤ 1/256 by norm_num)
  have hz' := lift_z_norm hz hz₁
  have hs' := C.lift_bound hz hz₁ hs he
  have hx : Close (lift z hz z) (shift 1) (1/2^390) :=
    ⟨hz'.trans (by norm_num), shift_norm.trans (by norm_num), by
      rw [lift_z_error]; exact hz₀.trans (by norm_num)⟩
  have hy : Close (lift z hz (C.out z s)) (mainTerm C.r (shift 1)) (1/2^390) :=
    ⟨(C.bound_out _ hz₂ hs hz' hs').trans (by norm_num),
      (mainTerm_bound C.hr C.hr' (shift_norm.trans (by norm_num))).trans (by norm_num),
      C.lift_jet hz hz₀ hs he⟩
  rw [lift_samples hz, Matrix.det_mul]
  apply mul_ne_zero (newton_unit hz).ne_zero
  rw [show diffM z hz (cols z (C.out z s)) = jets (lift z hz z) (lift z hz (C.out z s)) by
    ext i j; simp only [diffM, jets, of_apply, cols_map]]
  exact jets_nz C.hr C.hr' hx hy

end Singmaster.Cubic


