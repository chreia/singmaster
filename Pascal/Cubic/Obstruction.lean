module

public import Pascal.Cubic.Integral

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Submodule
open scoped Matrix.Norms.Operator
set_option exponentiation.threshold 2048

theorem small_bound {n u : ℝ} (hn : 0 < n)
    (hε : u^2*n ≤ 1/2^100) :
    (8192 * u)^28 * (40320 * (4*n)^14) < 1 := by
  by_contra! ha
  rw [show (8192 * u)^28 * (40320 * (4*n)^14) =
      40320 * (8192^2 * 4 * (u^2*n))^14 by ring] at ha
  have hb := ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hε (by positivity)) _) (by norm_num))
  norm_num at hb

theorem transformed_bound {Φ : Vec →ₐ[ℝ] Mat} {B : ℝ} {F : Idx → Vec}
    (hF : ∀ j, Mon Φ B (F j) (degree j)) :
    |(Matrix.of fun i j => Φ (F j) i 0).det| ≤ 40320 * B^14 := by
  apply deg_bound
  intro i j
  exact (norm_apply_le_linfty_opNorm (Φ (F j)) i 0).trans (hF j).bound

theorem too_small {n : ℝ} {z : Vec} (hz : Function.Injective z)
    (hn : 0 < n) (hε : ‖z‖^2*n ≤ 1/2^100) {F : Idx → Vec}
    (hF : ∀ j, Mon (lift z hz) (4*n) (F j) (degree j)) :
    (evalM F).det = 0 := by
  by_contra hd
  have h₀ := integral_bound (fun i j => (hF j).integral i) hd
  rw [lift_samples hz, det_mul, abs_mul] at h₀
  have h₁ : |(diffM z hz F).det| ≤ 40320 * (4*n)^14 := by
    exact transformed_bound hF
  have h₂ := newton_bound (z:=z) (ε:=‖z‖) (fun i => norm_le_pi_norm z i)
  have ha : 1 ≤ (8192 * ‖z‖)^28 * (40320 * (4*n)^14) :=
    h₀.trans (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity))
  exact (small_bound hn hε).not_ge ha

theorem coord_bound {n : ℝ} (hn : 0 < n) (Φ : Vec →ₐ[ℝ] Mat) {x y s : Vec}
    (hs : ‖Φ s‖ ≤ 1/16) (hy : ‖Φ y‖ ≤ 1) (hx : x * (1+s) = n • (1+y)) :
    ‖Φ x‖ ≤ 4*n := by
  have he : Φ x = n • (1+Φ y) - Φ x * Φ s := by
    rw [mul_add, mul_one] at hx
    exact (eq_sub_iff_add_eq).mpr (by simpa [map_add, map_smul, map_mul] using congrArg Φ hx)
  have hl : ‖Φ x‖ ≤ n * 2 + ‖Φ x‖*(1/16) := by
    conv_lhs => rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn]
    exact add_le_add (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (by rw [norm_one]; linarith)) hn.le)
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _)))
  linarith


theorem obstruction (C : Curve) (hη : C.η ≠ 0) {n m : ℝ} (hm : 0 < m) (hle : m ≤ n)
    {z s x y : Vec} (hz : Function.Injective z) (hz₀ : ‖z‖ ≤ 1/2^400)
    (hε : ‖z‖^2*n ≤ 1/2^100) (hs : ‖s‖ ≤ 1/16)
    (he : s = C.step z s) (hi : ∀ i, ∃ a : ℤ, x i = a) (hj : ∀ i, ∃ a : ℤ, y i = a)
    (hx₀ : ∀ i, x i ≠ 0)
    (hx : x * (1+s) = n • (1:Vec)) (hy : y * (1+s) = m • (1+z)) : False := by
  have hn := hm.trans_le hle
  have hlz : x*z ∈ span ℝ (line x y) := by
    have hz' : x*z = (n/m) • y - x := by
      have eh : m • (x * (1+z)) = n • y := by
        rw [← mul_smul_comm, ← hy, mul_left_comm, hx, mul_smul_comm, mul_one]
      rw [eq_sub_iff_add_eq, show x*z+x=x*(1+z) by ring, div_eq_inv_mul, mul_smul,
        ← eh, inv_smul_smul₀ hm.ne']
    rw [hz']
    exact sub_mem (smul_mem _ _ (subset_span (by simp [line]))) (mem_line_x x y)
  have hlw : x*C.out z s ∈ span ℝ (line x y) := by
    have hw : x*C.out z s = C.η⁻¹ • ((n • (1:Vec)-x) - C.θ • (x*z)) := by
      have eh : x*s = n • (1:Vec)-x := by
        rw [mul_add, mul_one] at hx
        exact (eq_sub_iff_add_eq).mpr (by rw [add_comm]; exact hx)
      rw [← eh, show x*s = C.θ • (x*z) + C.η • (x*C.out z s) by
        conv_lhs => rw [he, Curve.step, mul_add, mul_smul_comm, mul_smul_comm]]
      rw [add_sub_cancel_left, inv_smul_smul₀ hη]
    rw [hw]
    exact smul_mem _ _ (sub_mem (sub_mem (smul_mem _ _ (subset_span (by simp [line])))
      (mem_line_x x y)) (smul_mem _ _ hlz))
  obtain ⟨u,hu,v,hv,hd⟩ := select_pair (curve_nz C hz hz₀ hs he) hx₀ hlz hlw
  have hz₁ := hz₀.trans (show (1:ℝ)/2^400 ≤ 1/512 by norm_num)
  have hs' := C.lift_bound hz hz₁ hs he
  have mx : Mon (lift z hz) (4*n) x 1 :=
    ⟨hi, by rw [pow_one]; exact coord_bound hn _ hs' (y:=0) (by simp) (by simpa using hx)⟩
  have my : Mon (lift z hz) (4*n) y 1 :=
    ⟨hj, by rw [pow_one]; exact (coord_bound hm _ hs'
      ((lift_z_norm hz hz₁).trans (by norm_num)) hy).trans (by linarith)⟩
  exact hd (too_small hz hn hε (mx.columns my hu hv))

end Singmaster.Cubic

