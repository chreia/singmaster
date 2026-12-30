module

public import Wide.Polarization.Witt.Dual

/-!
# Detecting individual sectors and recovering homogeneous distributions
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι K : Type} [CommRing K] {p N : ℕ} [Fact p.Prime]

theorem component_support {w : ι → ℕ} (n : ℕ) (F : MvPolynomial ι K) :
    (weightedHomogeneousComponent w n F).support ⊆ F.support := by
  intro d hd
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
  split at hd
  · exact mem_support_iff.mpr hd
  · exact (hd rfl).elim

theorem component_bound {w v : ι → ℕ} (n : ℕ) (F : MvPolynomial ι K) :
    (weightedHomogeneousComponent w n F).weightedTotalDegree v ≤ F.weightedTotalDegree v :=
  Finset.sup_le_iff.mpr (fun _ hd => le_weightedTotalDegree _ (component_support n _ hd))

theorem component_score {w : ι × Bool → ℕ} (hw : Balanced p w)
    (F : Scalar ι (ZMod p)) {d : ι × Bool →₀ ℕ} (hd : Finsupp.weight w d = N) :
    score p (monomial d 1) (weightedHomogeneousComponent w N F) =
      score p (monomial d 1) F := by
  rw [← sub_eq_zero, ← map_sub]
  by_contra hn
  obtain ⟨f,hf,hh⟩ := score_weight hw hn
  rw [mem_support_iff] at hf
  apply hf
  simp [coeff_weightedHomogeneousComponent, hh.symm.trans hd]

theorem detect_support {w : ι × Bool → ℕ} (hw : Balanced p w)
    {F : Scalar ι (ZMod p)} (hF : F.weightedTotalDegree (weight p) < p*p)
    {e : ι × Bool →₀ ℕ} (he : e ∈ F.support) :
    ∃ d, Finsupp.weight w d = Finsupp.weight w e ∧ score p (monomial d 1) F ≠ 0 := by
  let G := weightedHomogeneousComponent w (Finsupp.weight w e) F
  have hg : G ≠ 0 := by
    intro hz
    rw [mem_support_iff] at he
    have h := congrArg (fun P => P.coeff e) hz
    simp [G, coeff_weightedHomogeneousComponent] at h
    exact he h
  obtain ⟨D,hD⟩ : ∃ D, score p D G ≠ 0 := by
    by_contra! hn
    exact hg (detect ((component_bound _ _).trans_lt hF) hn)
  obtain ⟨d, _, hd⟩ := score_source hD
  obtain ⟨f,hf,hf'⟩ := score_weight hw hd
  have hd' := hf'.trans
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ _) (mem_support_iff.mp hf))
  refine ⟨d, hd', ?_⟩
  rw [← component_score hw _ hd']
  exact hd

theorem component_distribution {D F : Scalar ι (ZMod p)}
    (hf : F.IsWeightedHomogeneous (weight p) N) :
    score p (weightedHomogeneousComponent (weight p) N D) F = score p D F := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  by_contra hn
  obtain ⟨d,hd,e,he,hh⟩ := score_same (balanced_weight p) hn
  rw [mem_support_iff] at hd
  apply hd
  simp [coeff_weightedHomogeneousComponent, hh.trans (hf (mem_support_iff.mp he))]

end Singmaster.Polarization.Witt

