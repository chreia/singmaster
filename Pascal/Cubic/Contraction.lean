module

public import Pascal.Cubic.Curve

@[expose] public section

noncomputable section
namespace Singmaster.Cubic.Curve
set_option exponentiation.threshold 2048

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable (C : Curve)

section Mapping
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [NormOneClass E] [CompleteSpace E]
  (Φ : Vec →ₐ[ℝ] E) {z s : Vec}

theorem bound_tail (hz : ‖z‖ ≤ 1/256) (hs : ‖s‖ ≤ 1/16) (hz' : ‖Φ z‖ ≤ 1/256)
    (hs' : ‖Φ s‖ ≤ 1/16) : ‖Φ (C.tail z s)‖ ≤ 6 := by
  have aux {c : ℕ → ℝ} (hc : Bdd c) {y : Vec} (hy : ‖y‖ ≤ 1/256)
      (hy' : ‖Φ y‖ ≤ 1/256) : ‖Φ (series c (arg y s))‖ ≤ 2 := by
    rw [map_series Φ hc ((arg_bound hy hs).trans (by norm_num))]
    exact series_bound hc ((bound_arg Φ hs hy' hs').trans (by norm_num))
  have h₁ := aux C.hc₁ (y:=0) (by simp) (by simp)
  have h₂ := aux C.hc₂ hz hz'
  have h₃ := aux C.hc₃ (C.neg_r hz) (by rw [map_smul]; exact C.neg_r hz')
  rw [tail, map_sub, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans ?_)
  norm_num

theorem bound_err (hz : ‖z‖ ≤ 1/256) (hs : ‖s‖ ≤ 1/16) (hz' : ‖Φ z‖ ≤ 1/256)
    (hs' : ‖Φ s‖ ≤ 1/16) : ‖Φ (C.err z s)‖ ≤ 12/2^400 := by
  have h : ‖1 + Φ s‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  rw [err, map_smul, map_mul, map_add, map_one, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul C.hh ((norm_mul_le _ _).trans (mul_le_mul h
    (C.bound_tail Φ hz hs hz' hs') (norm_nonneg _) (by norm_num))) (norm_nonneg _)
    (by norm_num)).trans ?_
  norm_num

omit [NormOneClass E] [CompleteSpace E] in
theorem map_out (hz : ‖z‖ ≤ 1/256) :
    Φ (C.out z s) = mainTerm C.r (Φ z) + Φ (C.err z s) := by
  rw [out, mainTerm, mainTerm, map_add, map_mul, map_pow,
      map_series Φ (coeff_bdd C.hr C.hr') (hz.trans (by norm_num))]

theorem bound_out (hz : ‖z‖ ≤ 1/256) (hs : ‖s‖ ≤ 1/16) (hz' : ‖Φ z‖ ≤ 1/256)
    (hs' : ‖Φ s‖ ≤ 1/16) : ‖Φ (C.out z s)‖ ≤ 1/1024 := by
  rw [C.map_out Φ hz]
  exact (norm_add_le _ _).trans ((add_le_add (mainTerm_bound C.hr C.hr' hz')
    (C.bound_err Φ hz hs hz' hs')).trans (by norm_num))

theorem bound_step (hz : ‖z‖ ≤ 1/256) (hs : ‖s‖ ≤ 1/16) (hz' : ‖Φ z‖ ≤ 1/256)
    (hs' : ‖Φ s‖ ≤ 1/16) : ‖Φ (C.step z s)‖ ≤ 1/16 := by
  rw [step, map_add, map_smul, map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul C.hθ hz' (norm_nonneg _) (by simp))
    (mul_le_mul C.hη (C.bound_out Φ hz hs hz' hs') (norm_nonneg _) (by norm_num))).trans ?_
  norm_num

end Mapping

variable {z s t : Vec}

theorem step_change (hz : ‖z‖ ≤ 1/256) (hs : ‖s‖ ≤ 1/16) (ht : ‖t‖ ≤ 1/16) :
    ‖C.step z s - C.step z t‖ ≤ 1/2 * ‖s-t‖ := by
  have h₁ : ‖C.tail z t‖ ≤ 6 := C.bound_tail (AlgHom.id ℝ Vec) hz ht hz ht
  have h₂ : ‖1+s‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h : ‖(1+s)*C.tail z s - (1+t)*C.tail z t‖ ≤ 102 * ‖s-t‖ := by
    rw [show (1+s)*C.tail z s - (1+t)*C.tail z t =
       (1+s)*(C.tail z s-C.tail z t) + (s-t)*C.tail z t by ring]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul h₂ (C.tail_change hz hs ht)
        (norm_nonneg _) (by norm_num)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))).trans ?_)
    exact le_of_eq (by ring)
  unfold step out err
  rw [add_sub_add_left_eq_sub, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul C.hη (mul_le_mul C.hh h (norm_nonneg _) (by norm_num))
    (by positivity) (by norm_num)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

theorem hom_bound {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [NormOneClass E]
    [CompleteSpace E] (Φ : Vec →ₐ[ℝ] E) (hz₀ : ‖z‖ ≤ 1/512) (hzΦ : ‖Φ z‖ ≤ 1/256)
    (hs : ‖s‖ ≤ 1/16) (he : s = C.step z s) : ‖Φ s‖ ≤ 1/16 := by
  have hz₁ : ‖z‖ ≤ 1/256 := by linarith
  have H (n : ℕ) : ∃ v : Vec, ‖v‖ ≤ 1/16 ∧ ‖Φ v‖ ≤ 1/16 ∧ ‖s-v‖ ≤ (1/2:ℝ)^n := by
    induction n with
    | zero =>
      refine ⟨0, by simp, by simp, ?_⟩
      rw [sub_zero, pow_zero]
      linarith
    | succ n ih =>
      obtain ⟨v, hv, hv', hd⟩ := ih
      refine ⟨C.step z v, C.bound_step (AlgHom.id ℝ Vec) hz₁ hv hz₁ hv,
        C.bound_step Φ hz₁ hv hzΦ hv', ?_⟩
      rw [pow_succ']
      conv_lhs => rw [he]
      exact (C.step_change hz₁ hs hv).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  choose v _ hv hd using H
  have h : Tendsto v atTop (𝓝 s) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    rw [norm_sub_rev]
    exact hd j
  have hΦ : Continuous Φ := Φ.toLinearMap.continuous_of_finiteDimensional
  exact le_of_tendsto' ((hΦ.tendsto _).comp h).norm hv

theorem lift_bound (hz : Function.Injective z) (hz₀ : ‖z‖ ≤ 1/512) (hs : ‖s‖ ≤ 1/16)
    (he : s = C.step z s) : ‖lift z hz s‖ ≤ 1/16 := by
  exact C.hom_bound (lift z hz) hz₀ (lift_z_norm hz hz₀) hs he

theorem lift_jet (hz : Function.Injective z) (hz₀ : ‖z‖ ≤ 1/2^400) (hs : ‖s‖ ≤ 1/16)
    (he : s = C.step z s) :
    ‖lift z hz (C.out z s) - mainTerm C.r (shift 1)‖ ≤ 1/2^390 := by
  have hz₁ := hz₀.trans (show (1:ℝ)/2^400 ≤ 1/512 by norm_num)
  have hz₂ := hz₁.trans (show (1:ℝ)/512 ≤ 1/256 by norm_num)
  have hz' := lift_z_norm hz hz₁
  have hs' := C.lift_bound hz hz₁ hs he
  have h := mainTerm_change C.hr C.hr' hz' (shift_norm.trans (by norm_num))
  rw [lift_z_error] at h
  rw [C.map_out _ hz₂, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  exact (add_le_add (h.trans (mul_le_mul_of_nonneg_left hz₀ (by norm_num)))
    (C.bound_err _ hz₂ hs hz' hs')).trans (by norm_num)

end Singmaster.Cubic.Curve


