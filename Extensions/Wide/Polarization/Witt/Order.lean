module

public import Wide.Polarization.Witt.Statement

/-!
# Total weight and order under polarization
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ K : Type} [CommRing K]

/-- Every exponent in a linear image is contributed by one input monomial. -/
theorem source_monomial (T : MvPolynomial ι K →ₗ[K] MvPolynomial σ K)
    {F : MvPolynomial ι K} {e : σ →₀ ℕ} (he : e ∈ (T F).support) :
    ∃ d ∈ F.support, e ∈ (T (monomial d 1)).support := by
  rw [mem_support_iff, F.as_sum, map_sum, coeff_sum] at he
  obtain ⟨d, hd, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  refine ⟨d, hd, mem_support_iff.mpr (fun hc => he ?_)⟩
  rw [show monomial d (F.coeff d) = F.coeff d • monomial d (1 : K) by
    simp [smul_monomial], map_smul, coeff_smul, hc, smul_zero]

namespace Polarizes

variable [Fintype ι] {p D q : ℕ} [Fact p.Prime] {A : σ → ι → ℤ}
  {T : Scalar ι (ZMod p) →ₗ[ZMod p] Scalar σ (ZMod p)}
  {F : Scalar ι (ZMod p)}

theorem support (h : Polarizes A D q p T) (hF : F.weightedTotalDegree (weight p) ≤ D)
    {e} (he : e ∈ (T F).support) :
    ∃ d ∈ F.support, Finsupp.weight (weight p) d = Finsupp.weight (weight p) e := by
  obtain ⟨d, hd, hm⟩ := source_monomial T he
  have hg := h.graded ((le_weightedTotalDegree (weight p) hd).trans hF)
    (isWeightedHomogeneous_monomial _ d (1 : ZMod p) rfl)
  exact ⟨d, hd, (hg (mem_support_iff.mp hm)).symm⟩

theorem total (h : Polarizes A D q p T) (hF : F.weightedTotalDegree (weight p) ≤ D) :
    (T F).weightedTotalDegree (weight p) ≤ F.weightedTotalDegree (weight p) := by
  refine Finset.sup_le_iff.mpr ?_
  intro e he
  obtain ⟨d, hd, hm⟩ := h.support hF he
  exact hm ▸ le_weightedTotalDegree (weight p) hd

theorem order (h : Polarizes A D q p T) (hF : F.weightedTotalDegree (weight p) ≤ D)
    {J : ℕ} (ho : ∀ d ∈ F.support, J < Finsupp.weight (weight p) d) :
    ∀ e ∈ (T F).support, J < Finsupp.weight (weight p) e := by
  intro e he
  obtain ⟨d, hd, hm⟩ := h.support hF he
  exact hm ▸ ho d hd

end Polarizes

end Singmaster.Polarization.Witt

