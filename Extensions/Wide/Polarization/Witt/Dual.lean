module

public import Wide.Polarization.Witt.Frobenius
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Perfectness of the finite distribution pairing
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ : Type} {p N : ℕ} [Fact p.Prime]

def band (ι : Type) (p N : ℕ) : Submodule (ZMod p) (Scalar ι (ZMod p)) :=
  restrictSupport (ZMod p) {d | Finsupp.weight (weight p) d ≤ N}

omit [Fact p.Prime] in
theorem mem_band {F : Scalar ι (ZMod p)} :
    F ∈ band ι p N ↔ F.weightedTotalDegree (weight p) ≤ N := by
  rw [band, mem_restrictSupport_iff, weightedTotalDegree, Finset.sup_le_iff]
  exact ⟨fun h d hd => h hd, fun h d hd => h d hd⟩

theorem mono_band {d : ι × Bool →₀ ℕ} {r : ZMod p}
    (hd : Finsupp.weight (weight p) d ≤ N) : monomial d r ∈ band ι p N :=
  (monomial_mem_restrictSupport _).mpr (Or.inl hd)

omit [Fact p.Prime] in
theorem homog_band {F : Scalar ι (ZMod p)}
    (h : F.IsWeightedHomogeneous (weight p) N) : F ∈ band ι p N :=
  mem_band.mpr (Finset.sup_le_iff.mpr (fun _ he => (h (mem_support_iff.mp he)).le))

theorem score_source {D F : Scalar ι (ZMod p)} (h : score p D F ≠ 0) :
    ∃ d ∈ D.support, score p (monomial d 1) F ≠ 0 := by
  rw [D.as_sum, map_sum, LinearMap.sum_apply] at h
  obtain ⟨d, hd, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨d, hd, fun he => h' ?_⟩
  rw [show monomial d (D.coeff d) = D.coeff d • monomial d (1 : ZMod p) by
    simp [smul_monomial], map_smul, LinearMap.smul_apply, he, smul_zero]

theorem detect_band {F : Scalar ι (ZMod p)} (hN : N < p*p)
    (hf : F ∈ band ι p N)
    (h : ∀ d, Finsupp.weight (weight p) d ≤ N → score p (monomial d 1) F = 0) : F = 0 := by
  apply detect ((mem_band.mp hf).trans_lt hN)
  intro D
  by_contra hn
  obtain ⟨d,_,hd⟩ := score_source hn
  exact hd (h d ((score_total hd).trans (mem_band.mp hf)))

theorem detect_eq {F G : Scalar ι (ZMod p)} (hN : N < p*p)
    (hf : F.weightedTotalDegree (weight p) ≤ N)
    (hg : G.weightedTotalDegree (weight p) ≤ N)
    (h : ∀ d, Finsupp.weight (weight p) d ≤ N →
      score p (monomial d 1) F = score p (monomial d 1) G) : F = G := by
  apply sub_eq_zero.mp
  refine detect_band hN ((band _ _ _).sub_mem (mem_band.mpr hf) (mem_band.mpr hg)) ?_
  exact fun d hd => by rw [map_sub, h d hd, sub_self]

def pairing (ι : Type) (p N : ℕ) [Fact p.Prime] :
    band ι p N →ₗ[ZMod p] Module.Dual (ZMod p) (band ι p N) :=
  (score p).compl₁₂ (band _ _ _).subtype (band _ _ _).subtype

theorem pairing_apply (D F : band ι p N) : pairing ι p N D F = score p D.val F.val := rfl

theorem pairing_injective (hN : N < p*p) :
    Function.Injective (pairing ι p N).flip := by
  intro F G h
  apply Subtype.ext
  apply detect_eq hN (mem_band.mp F.prop) (mem_band.mp G.prop)
  intro d hd
  exact DFunLike.congr_fun h (⟨monomial d 1,mono_band hd⟩ : band ι p N)

instance [Finite ι] : Module.Finite (ZMod p) (band ι p N) := by
  have := (Finsupp.finite_of_nat_weight_le (weight (ι := ι) p) weight_ne_zero N).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport _ _)

theorem pairing_perfect [Finite ι] (hN : N < p*p) :
    Function.Bijective (pairing ι p N).flip :=
  ⟨pairing_injective hN,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp (pairing_injective hN)⟩

theorem pairing_dual [Finite ι] (hN : N < p*p) :
    Function.Bijective (pairing ι p N) :=
  LinearMap.flip_bijective_iff₁.mp (pairing_perfect hN)

/-- Transpose a map on distributions with respect to the Witt differential pairing. -/
def adjoint [Finite σ] (hN : N < p*p)
    (P : Scalar σ (ZMod p) →ₗ[ZMod p] Scalar ι (ZMod p)) :
    Scalar ι (ZMod p) →ₗ[ZMod p] Scalar σ (ZMod p) :=
  let e := LinearEquiv.ofBijective (pairing σ p N).flip (pairing_perfect hN)
  (band σ p N).subtype.comp (e.symm.toLinearMap.comp
    ((score p).flip.compl₂ (P.comp (band σ p N).subtype)))

theorem adjoint_bound [Finite σ] (hN : N < p*p)
    (P : Scalar σ (ZMod p) →ₗ[ZMod p] Scalar ι (ZMod p)) (F : Scalar ι (ZMod p)) :
    (adjoint hN P F).weightedTotalDegree (weight p) ≤ N := by
  let e := LinearEquiv.ofBijective (pairing σ p N).flip (pairing_perfect hN)
  exact mem_band.mp (e.symm (((score p).flip.compl₂
      (P.comp (band σ p N).subtype)) F)).prop

theorem adjoint_score [Finite σ] (hN : N < p*p)
    (P : Scalar σ (ZMod p) →ₗ[ZMod p] Scalar ι (ZMod p))
    (F : Scalar ι (ZMod p)) {D : Scalar σ (ZMod p)} (hD : D ∈ band σ p N) :
    score p D (adjoint hN P F) = score p (P D) F := by
  let e := LinearEquiv.ofBijective (pairing σ p N).flip (pairing_perfect hN)
  exact DFunLike.congr_fun (e.apply_symm_apply
    (((score p).flip.compl₂ (P.comp (band σ p N).subtype)) F)) (⟨D,hD⟩ : band σ p N)

end Singmaster.Polarization.Witt

