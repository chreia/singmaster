module

public import Pascal.Cubic.Newton
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Finset
open scoped Matrix.Norms.Operator

theorem shift_norm : ‖shift 1‖ ≤ 1 / 512 := by
  rw [Matrix.linfty_opNorm_def]
  let a : NNReal := ⟨1/512, by norm_num⟩
  change _ ≤ (a : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le (fun i _ => ?_)
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  calc
    _ ≤ ∑ _ : Idx, (1:ℝ)/4096 := by
      apply Finset.sum_le_sum
      intro j _
      simp only [coe_nnNorm, Real.norm_eq_abs, shift, Matrix.of_apply]
      split <;> norm_num
    _ = _ := by change _ = (1:ℝ)/512; norm_num [Idx]

theorem lift_z_norm {z : Vec} (hz : Function.Injective z) (hs : ‖z‖ ≤ 1 / 512) :
    ‖lift z hz z‖ ≤ 1 / 256 := by
  rw [lift_z hz]
  refine (norm_add_le _ _).trans ?_
  rw [Matrix.linfty_opNorm_diagonal]
  linarith [shift_norm]

theorem lift_z_error {z : Vec} (hz : Function.Injective z) :
    ‖lift z hz z - shift 1‖ = ‖z‖ := by
  rw [lift_z hz, add_sub_cancel_right, Matrix.linfty_opNorm_diagonal]

def Bdd (c : ℕ → ℝ) := ∀ k, |c k| ≤ 1

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [NormOneClass E]

def series (c : ℕ → ℝ) (v : E) : E := ∑' k, c k • v^k

theorem geometric : HasSum (fun k : ℕ => ((1:ℝ) / 2)^k) 2 := by
  convert hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2 < 1 by norm_num) using 1
  norm_num

theorem series_term {c : ℕ → ℝ} (hc : Bdd c) {v : E} (hv : ‖v‖ ≤ 1/2) (k : ℕ) :
    ‖c k • v^k‖ ≤ (1/2 : ℝ)^k := by
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hc k)).trans ?_
  exact (norm_pow_le v k).trans (pow_le_pow_left₀ (norm_nonneg _) hv k)

theorem series_sum [CompleteSpace E] {c : ℕ → ℝ} (hc : Bdd c) {v : E} (hv : ‖v‖ ≤ 1/2) :
    HasSum (fun k => c k • v^k) (series c v) :=
  (geometric.summable.of_norm_bounded (series_term hc hv)).hasSum

theorem series_bound [CompleteSpace E] {c : ℕ → ℝ} (hc : Bdd c) {v : E} (hv : ‖v‖ ≤ 1/2) :
    ‖series c v‖ ≤ 2 := (series_sum hc hv).norm_le_of_bounded geometric (series_term hc hv)

omit [NormedAlgebra ℝ E] in
theorem pow_change {v w : E} (hv : ‖v‖ ≤ 1/4) (hw : ‖w‖ ≤ 1/2) (k : ℕ) :
    ‖v^k - w^k‖ ≤ (1/2 : ℝ)^k * (4 * ‖v-w‖) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', show v * v^k - w * w^k =
      v * (v^k - w^k) + (v - w)*w^k by rw [mul_sub, sub_mul]; abel]
    have h₁ := (norm_mul_le v (v^k - w^k)).trans
      (mul_le_mul hv ih (norm_nonneg _) (by norm_num))
    have h₂ := (norm_mul_le (v-w) (w^k)).trans (mul_le_mul_of_nonneg_left
      ((norm_pow_le w k).trans (pow_le_pow_left₀ (norm_nonneg _) hw k)) (norm_nonneg _))
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    exact le_of_eq (by rw [pow_succ]; ring)

theorem series_change [CompleteSpace E] {c : ℕ → ℝ} (hc : Bdd c) {v w : E}
    (hv : ‖v‖ ≤ 1/4) (hw : ‖w‖ ≤ 1/2) :
    ‖series c v - series c w‖ ≤ 8 * ‖v-w‖ := by
  have hs := (series_sum hc (show ‖v‖ ≤ 1/2 by linarith)).sub (series_sum hc hw)
  rw [show 8 * ‖v-w‖ = 2 * (4 * ‖v-w‖) by ring]
  refine hs.norm_le_of_bounded (geometric.mul_right _) (fun k => ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc k)).trans (pow_change hv hw k)

omit [NormOneClass E] in
theorem map_series (Φ : Vec →ₐ[ℝ] E) {c : ℕ → ℝ} (hc : Bdd c) {v : Vec} (hv : ‖v‖ ≤ 1/2) :
    Φ (series c v) = series c (Φ v) := by
  have hΦ : Continuous Φ := Φ.toLinearMap.continuous_of_finiteDimensional
  have h := (series_sum hc hv).map Φ hΦ
  simp only [Function.comp_def, map_smul, map_pow] at h
  exact h.tsum_eq.symm

theorem series_apply {c : ℕ → ℝ} (hc : Bdd c) {v : Vec} (hv : ‖v‖ ≤ 1/2) (i : Idx) :
    series c v i = series c (v i) := map_series (Pi.evalAlgHom ℝ _ i) hc hv

end Singmaster.Cubic


