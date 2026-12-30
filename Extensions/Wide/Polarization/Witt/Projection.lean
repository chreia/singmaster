module

public import Wide.Polarization.Witt.LayerChange
public import Wide.Polarization.Witt.Intertwine

/-!
# Truncated two-slot module projection
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ K : Type} [CommRing K]

/-- First project positive exponents, then change the positive generators,
then project the base exponents. -/
def project (W : ι → MvPolynomial σ K)
    (V U : MvPolynomial σ K →ₗ[K] MvPolynomial ι K) : Scalar σ K →ₗ[K] Scalar ι K where
  toFun F := rejoin (byCoeff U (correct W (byOuter V (separate F))))
  map_add' F G := by simp only [map_add]
  map_smul' a F := by
    simp only [separate_smul, map_smul, correct_smul, rejoin_smul, RingHom.id_apply]

theorem project_apply (W : ι → MvPolynomial σ K)
    (V U : MvPolynomial σ K →ₗ[K] MvPolynomial ι K) (F : Scalar σ K) :
    project W V U F = rejoin (byCoeff U (correct W (byOuter V (separate F)))) := rfl

theorem factor_monomial (d : ι →₀ ℕ) (i : ι) (r : ℕ) (hr : r ≤ d i) :
    (monomial d 1 : MvPolynomial ι K) =
      X i^r * monomial (d - Finsupp.single i r) 1 := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le (show Finsupp.single i r ≤ d from Finsupp.single_le_iff.mpr hr)]

variable {p D q : ℕ} [Fact p.Prime] [Fintype σ] {A : σ → ι → ℤ}
    {W : ι → MvPolynomial σ (ZMod p)}
    {V U : MvPolynomial σ (ZMod p) →ₗ[ZMod p] MvPolynomial ι (ZMod p)}

theorem project_one (hV : Linear.Project A D q p V)
    (hU : Linear.Project A (D*p) (q*p) p U) : project W V U 1 = 1 := by
  rw [project_apply, map_one, byOuter_one _ hV.one, map_one, byCoeff_one _ hU.one, map_one]

theorem project_cap (hV : Linear.Project A D q p V)
    (hU : Linear.Project A (D*p) (q*p) p U)
    (d : σ × Bool →₀ ℕ) (b : σ) (hd : 2*q*p ≤ sector p d b) :
    project W V U (monomial d 1) = 0 := by
  rw [project_apply]
  by_cases hb : q ≤ d (b,true)
  · rw [factor_monomial _ _ _ hb, map_mul, map_pow, separate_top, byOuter_cap hV, map_zero,
      map_zero, map_zero]
  · have hp := Nat.mul_le_mul_left p (le_of_not_ge hb)
    unfold sector at hd
    rw [mul_assoc, mul_comm q p] at hd
    have hl : q*p ≤ d (b,false) := by rw [mul_comm]; omega
    rw [factor_monomial _ _ _ hl, map_mul, map_pow, separate_base, ← map_pow, byOuter_inner,
      map_mul (correct W), correct_C, byCoeff_cap hU, map_zero]

variable [Fintype ι]

theorem project_grade (hW : Triangular A W)
    (hV : Linear.Project A D q p V) (hU : Linear.Project A (D*p) (q*p) p U)
    {F : Scalar σ (ZMod p)} {n : ℕ} (h : F.IsWeightedHomogeneous (weight p) n) :
    (project W V U F).IsWeightedHomogeneous (weight p) n := by
  rw [project_apply]
  refine rejoin_grade (Joint.byCoeff_grade ?_ one_pos hU)
  exact correct_grade ((separate_grade h).byOuter_grade (Fact.out : p.Prime).pos hV)
    hW.homogeneous

theorem project_step (hW : Triangular A W)
    (hV : Linear.Project A D q p V) (hU : Linear.Project A (D*p) (q*p) p U)
    (j : ι × Bool) {F : Scalar σ (ZMod p)} {n : ℕ}
    (h : F.IsWeightedHomogeneous (weight p) n) (hn : n + weight p j ≤ D*p) :
    project W V U (symbol A W j * F) = X j * project W V U F := by
  have hp := (Fact.out : p.Prime).pos
  have hl : n < D*p := lt_of_lt_of_le
    (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (weight_ne_zero _))) hn
  rw [project_apply, project_apply, map_mul separate]
  rcases j with ⟨i,b⟩
  cases b
  · have hg := correct_grade ((separate_grade h).byOuter_grade hp hV) hW.homogeneous
    rw [symbol, separate_slot_base, byOuter_inner, map_mul (correct W), correct_C,
      hg.byCoeff_mul one_pos hU (by simpa using hl), map_mul, rejoin_C, slot_X]
  · have hg := separate_grade h
    rw [symbol, map_add, separate_slot_top, separate_slot_base, add_mul, map_add,
      hg.byOuter_mul hp hV hl, byOuter_inner, map_add, map_mul (correct W), correct_X,
      map_mul (correct W), correct_C, ← add_mul, sub_add_cancel,
      byCoeff_X, map_mul, rejoin_X]

theorem project_retracts (hW : Triangular A W)
    (hV : Linear.Project A D q p V) (hU : Linear.Project A (D*p) (q*p) p U) :
    Retracts A W (D*p) q (project W V U) where
  one := project_one hV hU
  graded := project_grade hW hV hU
  cap := project_cap hV hU
  step := project_step hW hV hU

end Singmaster.Polarization.Witt

