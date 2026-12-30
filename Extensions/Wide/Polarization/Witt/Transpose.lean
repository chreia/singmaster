module

public import Wide.Polarization.Witt.Triangular

/-!
# Transposing the truncated module projection
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ : Type} {p N q : ℕ} [Fact p.Prime]

theorem score_high {D F : Scalar ι (ZMod p)} {n : ℕ}
    (hd : D.IsWeightedHomogeneous (weight p) n)
    (hf : F.weightedTotalDegree (weight p) < n) : score p D F = 0 := by
  by_contra hn
  obtain ⟨d,hd',e,he,hh⟩ := score_same (balanced_weight p) hn
  exact (not_lt.mpr (hh.symm.trans (hd (mem_support_iff.mp hd'))).ge)
    ((le_weightedTotalDegree _ he).trans_lt hf)

variable [Fintype σ]

/-- A graded projection killing excessive channel weights and intertwining each
generator whenever the product stays in range. -/
structure Retracts (A : σ → ι → ℤ) (W : ι → MvPolynomial σ (ZMod p)) (N q : ℕ)
    (P : Scalar σ (ZMod p) →ₗ[ZMod p] Scalar ι (ZMod p)) : Prop where
  one : P 1 = 1
  graded {E : Scalar σ (ZMod p)} {e : ℕ} :
    E.IsWeightedHomogeneous (weight p) e → (P E).IsWeightedHomogeneous (weight p) e
  cap (d : σ × Bool →₀ ℕ) (b : σ) : 2*q*p ≤ sector p d b → P (monomial d 1) = 0
  step (j : ι × Bool) {E : Scalar σ (ZMod p)} {e : ℕ} :
    E.IsWeightedHomogeneous (weight p) e → e + weight p j ≤ N →
      P (symbol A W j * E) = X j * P E

namespace Retracts

variable {A : σ → ι → ℤ} {W : ι → MvPolynomial σ (ZMod p)}
    {P : Scalar σ (ZMod p) →ₗ[ZMod p] Scalar ι (ZMod p)}
    {F : Scalar ι (ZMod p)}

theorem adjoint_graded (h : Retracts A W N q P) (hN : N < p*p) {n : ℕ}
    (hf : F.IsWeightedHomogeneous (weight p) n) :
    (adjoint hN P F).IsWeightedHomogeneous (weight p) n := by
  intro e he
  obtain ⟨d,hd,hh⟩ := detect_support (balanced_weight p)
    ((adjoint_bound hN P F).trans_lt hN) (mem_support_iff.mpr he)
  have hd' := (score_total hh).trans (adjoint_bound hN P F)
  rw [adjoint_score _ _ _ (mono_band hd')] at hh
  obtain ⟨i,hi,j,hj,hij⟩ := score_same (balanced_weight p) hh
  have hg := h.graded (isWeightedHomogeneous_monomial _ d (1 : ZMod p) rfl)
  exact hd.symm.trans ((hg (mem_support_iff.mp hi)).symm.trans
    (hij.trans (hf (mem_support_iff.mp hj))))

theorem adjoint_cap (h : Retracts A W N q P) (hN : N < p*p)
    (F : Scalar ι (ZMod p)) {e} (he : e ∈ (adjoint hN P F).support) (b : σ) :
    sector p e b < 2*q*p := by
  classical
  obtain ⟨d,hd,hh⟩ := detect_support (balanced_axis p b)
    ((adjoint_bound hN P F).trans_lt hN) he
  rw [axis_weight, axis_weight] at hd
  have hd' := (score_total hh).trans (adjoint_bound hN P F)
  by_contra! hn
  rw [adjoint_score _ _ _ (mono_band hd'), h.cap d b (hn.trans hd.ge),
    map_zero, LinearMap.zero_apply] at hh
  exact hh rfl

theorem adjoint_one (h : Retracts A W N q P) (hN : N < p*p) :
    adjoint hN P 1 = 1 := by
  have hc : constantCoeff (adjoint hN P 1) = 1 := by
    rw [← score_one, adjoint_score _ _ _
      (show (1 : Scalar σ (ZMod p)) ∈ band σ p N from mono_band (by simp)), h.one, score_one, map_one]
  have hg := h.adjoint_graded hN (isWeightedHomogeneous_one _ _)
  have hu := eq_monomial_of_support_subset_singleton
    (φ := adjoint hN P 1) (d₀ := 0)
    (fun d hd => exponent_zero (hg (mem_support_iff.mp hd)))
  rw [← constantCoeff_eq, hc, ← one_def] at hu
  exact hu

end Retracts

end Singmaster.Polarization.Witt

