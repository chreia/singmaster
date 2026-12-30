module

public import Wide.Polarization.Witt.Operator

/-!
# The differential pairing respects every balanced weight
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ τ K : Type} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]

@[elab_as_elim] theorem index_induction {P : (ι →₀ ℕ) → Prop} (d : ι →₀ ℕ)
    (zero : P 0)
    (step : ∀ e j, P e → P (e + Finsupp.single j 1)) : P d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i b d _ h hd =>
    clear h
    induction b with
    | zero => simpa
    | succ b ih => rw [Finsupp.single_add, ← add_assoc]; exact step _ _ ih

theorem monomial_inc (d : ι →₀ ℕ) (j : ι) (c : K) :
    monomial (d + Finsupp.single j 1) c = monomial d c * X j := by
  rw [monomial_add_single, pow_one]

theorem gen_weight {w : ι × Bool → ℕ} (hw : Balanced p w)
    {F : Scalar ι K} {e} (j : ι × Bool) (he : e ∈ (gen p j F).support) :
    ∃ d ∈ F.support, w j + Finsupp.weight w e = Finsupp.weight w d := by
  obtain ⟨d,hd,hm⟩ := source_monomial (gen p j) he
  have h := diff_weight hw (isWeightedHomogeneous_monomial _ d (1 : K) rfl) (testIndex p j) hm
  rw [test_weight hw] at h
  exact ⟨d,hd,h⟩

theorem op_weight {w : ι × Bool → ℕ} (hw : Balanced p w)
    {F : Scalar ι K} {d e} (he : e ∈ (op p (monomial d 1) F).support) :
    ∃ f ∈ F.support, Finsupp.weight w d + Finsupp.weight w e = Finsupp.weight w f := by
  induction d using index_induction generalizing F with
  | zero =>
    rw [← one_def, op_one] at he
    exact ⟨e,he,by simp⟩
  | step d j ih =>
    rw [monomial_inc, op_mul, op_X] at he
    obtain ⟨f,hf,hde⟩ := ih he
    obtain ⟨g,hg,hfg⟩ := gen_weight hw j hf
    refine ⟨g,hg,?_⟩
    rw [map_add, Finsupp.weight_single, one_smul, ← hfg, ← hde, add_comm _ (w j),
      add_assoc]

theorem score_weight {w : ι × Bool → ℕ} (hw : Balanced p w)
    {F : Scalar ι K} {d} (hd : score p (monomial d 1) F ≠ 0) :
    ∃ f ∈ F.support, Finsupp.weight w d = Finsupp.weight w f := by
  rw [score_apply, constantCoeff_eq] at hd
  simpa only [map_zero, add_zero] using op_weight hw (mem_support_iff.mpr hd)

theorem score_total {F : Scalar ι K} {d} (hd : score p (monomial d 1) F ≠ 0) :
    Finsupp.weight (weight p) d ≤ F.weightedTotalDegree (weight p) := by
  obtain ⟨e,he,h⟩ := score_weight (balanced_weight p) hd
  exact h.le.trans (le_weightedTotalDegree _ he)

theorem score_same {w : ι × Bool → ℕ} (hw : Balanced p w)
    {D F : Scalar ι K} (h : score p D F ≠ 0) :
    ∃ d ∈ D.support, ∃ e ∈ F.support, Finsupp.weight w d = Finsupp.weight w e := by
  rw [D.as_sum, map_sum, LinearMap.sum_apply] at h
  obtain ⟨d, hd, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨d, hd, score_weight hw (fun he => h' ?_)⟩
  rw [show monomial d (D.coeff d) = D.coeff d • monomial d (1 : K) by
    simp [smul_monomial], map_smul, LinearMap.smul_apply, he, smul_zero]

theorem op_total (D F : Scalar ι K) :
    (op p D F).weightedTotalDegree (weight p) ≤ F.weightedTotalDegree (weight p) := by
  refine Finset.sup_le_iff.mpr ?_
  intro e he
  rw [mem_support_iff, D.as_sum, map_sum, LinearMap.sum_apply, coeff_sum] at he
  obtain ⟨d, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have he' : e ∈ (op p (monomial d 1) F).support := by
    rw [mem_support_iff]
    intro h'
    rw [show monomial d (D.coeff d) = D.coeff d • monomial d (1 : K) by
      simp [smul_monomial], map_smul, LinearMap.smul_apply, coeff_smul, h', smul_zero] at h
    exact h rfl
  obtain ⟨f,hf,he⟩ := op_weight (balanced_weight p) he'
  exact (Nat.le_add_left _ _).trans (he.le.trans (le_weightedTotalDegree _ hf))

end Singmaster.Polarization.Witt

