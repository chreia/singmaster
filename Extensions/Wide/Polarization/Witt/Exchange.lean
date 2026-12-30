module

public import Wide.Polarization.Witt.Statement

/-!
# Exchanging two sets of polynomial increments
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ K : Type} [CommRing K]

/-- Exchange the outer and inner variables of an iterated polynomial. -/
def flipVars : MvPolynomial ι (MvPolynomial σ K) →+* MvPolynomial σ (MvPolynomial ι K) :=
  eval₂Hom (MvPolynomial.map C) (fun i => C (X i))

@[simp] theorem flipVars_C (F : MvPolynomial σ K) :
    (flipVars (ι := ι)) (C F) = MvPolynomial.map C F := eval₂Hom_C _ _ _

@[simp] theorem flipVars_X (i : ι) :
    (flipVars (σ := σ) (K := K)) (X i) = C (X i) := eval₂Hom_X' _ _ _

@[simp] theorem flipVars_map_C (F : MvPolynomial ι K) :
    (flipVars (σ := σ)) (MvPolynomial.map C F) = C F := by
  induction F using MvPolynomial.induction_on with
  | C => simp
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF => simp only [map_mul, map_X, flipVars_X, hF]

theorem flipVars_monomial (e : ι →₀ ℕ) (c : MvPolynomial σ K) :
    flipVars (monomial e c) = MvPolynomial.map C c * C (monomial e 1) := by
  rw [show monomial e c = C c * MvPolynomial.map C (monomial e (1 : K)) by
    simp [map_monomial, C_mul_monomial], map_mul, flipVars_C, flipVars_map_C]

theorem coeff_flipVars (F : MvPolynomial ι (MvPolynomial σ K)) (i : ι →₀ ℕ) (j : σ →₀ ℕ) :
    ((flipVars F).coeff j).coeff i = (F.coeff i).coeff j := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [flipVars_monomial, mul_comm, coeff_C_mul, coeff_map, mul_comm, coeff_C_mul]
    by_cases h : e = i <;> simp [coeff_monomial, h]
  | add F G hF hG =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF, hG]

end Singmaster.Polarization.Witt

