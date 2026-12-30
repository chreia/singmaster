module

public import Wide.Polarization.Witt.OperatorWeight
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Invariant first derivatives in a single channel
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι K : Type} [CommRing K] {p : ℕ}

theorem first_coeff (a : ι) (F : MvPolynomial ι K) :
    constantCoeff (pderiv a F) = F.coeff (Finsupp.single a 1) := by
  rw [constantCoeff_eq, coeff_pderiv]
  simp

theorem first_carry [DecidableEq ι] (hp : p.Prime) (s a : ι) (U : K) :
    constantCoeff (pderiv a (Contact.carry p (C U) (X s))) =
      if s = a then -U^(p-1) else 0 := by
  rw [first_coeff, Contact.carry, coeff_neg, coeff_sum]
  have hp2 := hp.two_le
  have hcoef (i : ℕ) :
      (C U ^ i * X s ^ (p-i) * ((p.choose i / p : ℕ) : MvPolynomial ι K)).coeff
          (Finsupp.single a 1) =
        (U^i * (p.choose i / p : ℕ)) * (if s = a ∧ p-i = 1 then (1:K) else 0) := by
    rw [mul_right_comm, ← map_pow, ← map_natCast C, ← map_mul, coeff_C_mul, coeff_single_X_pow]
    simp
  simp_rw [hcoef]
  rw [Finset.sum_eq_single_of_mem (p-1)]
  · rw [Nat.choose_symm hp.pos, Nat.choose_one_right, Nat.div_self hp.pos]
    by_cases he : s = a <;> simp [he, show p-(p-1)=1 by omega]
  · simp only [Finset.mem_erase, Finset.mem_range]
    omega
  · intro i hi hne
    simp [show p-i ≠ 1 by omega]

variable [Fact p.Prime] [CharP K p]

@[simp] theorem series_const (F : Scalar ι K) : constantCoeff (series (coordinate p) F) = F := by
  have hh : constantCoeff.comp (series (coordinate (ι := ι) (K := K) p)) = RingHom.id _ := by
    apply ext_coords (p := p) (by simp)
    intro i
    have hc (x : W p (Scalar ι K)) :
        W.map constantCoeff (W.map (C (σ := ι × Bool)) x) = x := by ext <;> simp
    have hx : W.map constantCoeff (W.map (MvPolynomial.map (C (σ := ι × Bool)))
        (coordinate (K := K) p i)) = 0 := by ext <;> simp
    rw [map_comp_apply, series_coordinate, map_add, hc, hx, add_zero]
    rfl
  exact DFunLike.congr_fun hh F

theorem first_var (i : ι) (j : ι × Bool) :
    constantCoeff (pderiv (i,false) (series (coordinate p) (X j : Scalar ι K))) =
      pderiv (i,false) (X j) - X (i,false)^(p-1) * pderiv (i,true) (X j) := by
  classical
  rcases j with ⟨j,b⟩
  by_cases h : j = i
  · subst j
    cases b <;> simp [series, W.add_hi, first_carry (Fact.out : p.Prime)]
  · cases b <;> simp [series, W.add_hi, first_carry (Fact.out : p.Prime), h]

theorem gen_base (i : ι) (F : Scalar ι K) :
    gen p (i,false) F =
      pderiv (i,false) F - X (i,false)^(p-1) * pderiv (i,true) F := by
  change (series (coordinate p) F).coeff (Finsupp.single (i,false) 1) = _
  rw [← first_coeff]
  induction F using MvPolynomial.induction_on with
  | C u => simp
  | add F G hF hG =>
    rw [map_add, map_add, map_add, hF, hG, map_add, map_add]
    ring
  | mul_X F j hF =>
    rw [map_mul, pderiv_mul, map_add, map_mul, map_mul, hF, first_var,
      series_const, series_const, pderiv_mul, pderiv_mul]
    ring

end Singmaster.Polarization.Witt

