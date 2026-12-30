module

public import Pascal.Contact.Jets
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Elimination by invariant derivations

For a nonzero polynomial u independent of the positive slots, the expression
u D f - (D u) f kills the coefficient u of f. The key point is that the
expression stays nonzero when a positive derivative of f is u. Indeed an
Euler derivative has zero intersection with the kernel of the same operator.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p : ℕ} {a b t : Slot} {f u : Poly K}

/-- The invariant derivation for the base and positive slots of one row. -/
def D (p : ℕ) (a b : Slot) (f : Poly K) : Poly K :=
  pderiv a f - X a ^ (p-1) * pderiv b f

theorem D_mul (p : ℕ) (a b : Slot) (f g : Poly K) :
    D p a b (f*g) = D p a b f * g + f * D p a b g := by
  simp only [D, pderiv_mul]
  ring

theorem D_comm (p : ℕ) (b : Slot) (hat : a ≠ t) (f : Poly K) :
    pderiv t (D p a b f) = D p a b (pderiv t f) := by
  rw [D, D, map_sub, pderiv_mul, pderiv_pow, pderiv_X_of_ne hat, mul_zero, zero_mul,
    zero_add, pderiv_comm t a, pderiv_comm t b]

theorem coeff_euler (a : Slot) (f : Poly K) (i : Exponent) :
    (X a * pderiv a f).coeff i = f.coeff i * (i a : K) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [mul_add, hf, hg, add_mul]
  | monomial j c =>
    rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← map_natCast C, coeff_C_mul,
      coeff_monomial]
    split
    next h => rw [h, mul_comm]
    next => simp

theorem euler_eq_zero [IsDomain K] (h : pderiv a (X a * pderiv a f) = 0) :
    X a * pderiv a f = 0 := by
  ext i
  have hh := coeff_euler a (X a * pderiv a f) i
  simp only [h, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hh ⊢
  rcases mul_eq_zero.mp hh.symm with h' | h'
  · exact h'
  · rw [coeff_euler, h', mul_zero]

/-- One subtraction, with no division or extension of the coefficient ring. -/
def step (p : ℕ) (a b : Slot) (u f : Poly K) : Poly K :=
  u * D p a b f - D p a b u * f

theorem step_comm (p : ℕ) (b : Slot) (hat : a ≠ t) (hu : pderiv t u = 0)
    (f : Poly K) : pderiv t (step p a b u f) = step p a b u (pderiv t f) := by
  rw [step, step, map_sub, pderiv_mul, pderiv_mul, D_comm p b hat, D_comm p b hat, hu]
  simp [D]

theorem step_self (p : ℕ) (a b : Slot) (u : Poly K) : step p a b u u = 0 := by
  rw [step, mul_comm, sub_self]

theorem step_zero (p : ℕ) (a b : Slot) (u : Poly K) : step p a b u 0 = 0 := by
  simp [step, D]

variable [IsDomain K] [Fact p.Prime] [CharP K p]

/-- The obstruction to a vanishing subtraction is the monomial x^p u^p.
It is killed by the x derivative, but would have to be an Euler derivative. -/
theorem step_ne_zero (a : Slot) (hu : u ≠ 0) (hb : pderiv b u = 0)
    (hf : pderiv b f = u) : step p a b u f ≠ 0 := by
  intro h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have zero (g : Poly K) : pderiv a (g^p) = 0 := by
    rw [pderiv_pow, CharP.cast_eq_zero _ p, zero_mul, zero_mul]
  have pu : u * u^(p-1) = u^p := by rw [← pow_succ', Nat.sub_add_cancel hp]
  have dv := zero u
  rw [← pu, pderiv_mul] at dv
  have calc₁ : u * pderiv a (u^(p-1)*f) =
      u^(p-1)*(u*pderiv a f - pderiv a u*f) := by
    rw [pderiv_mul]
    rw [mul_add, ← mul_assoc, eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans dv)]
    ring
  have calc₂ : u*pderiv a f - pderiv a u*f = X a^(p-1)*u^2 := by
    rw [step, D, D, hf, hb, mul_zero, sub_zero] at h
    rw [← sub_eq_zero]
    convert h using 1
    ring
  have key : X a * pderiv a (u^(p-1)*f) = (X a*u)^p := by
    apply mul_left_cancel₀ hu
    rw [mul_left_comm, calc₁, calc₂, mul_pow]
    conv_rhs =>
      arg 2
      rw [← pu, ← show X a * X a^(p-1) = (X a : Poly K)^p by
        rw [← pow_succ', Nat.sub_add_cancel hp]]
    ring
  have hzero := euler_eq_zero (a := a) (f := u^(p-1)*f) (by rw [key, zero])
  exact pow_ne_zero p (mul_ne_zero (X_ne_zero _) hu) (key.symm.trans hzero)

end Singmaster.Contact.Elimination

end
