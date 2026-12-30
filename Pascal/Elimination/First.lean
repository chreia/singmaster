module

public import Pascal.Elimination.Basic
public import Pascal.Contact.Derivative

/-!
# The first invariant coefficient

The coefficient of the base increment in a Witt expansion is the
derivation D. Only the last term of the carry contributes to it.
-/

@[expose] public section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p : ℕ} {a b : Slot}

/-- Base and positive slots belonging to the same row. -/
def Row (a b : Slot) : Prop := (a = x ∧ b = z) ∨ (a = y ∧ b = w)

theorem Row.base_ne (h : Row a b) : a ≠ z ∧ a ≠ w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem carry_zero (p : ℕ) (A : K) : carry p A 0 = 0 := by
  rw [carry]
  apply neg_eq_zero.mpr
  apply Finset.sum_eq_zero
  intro i hi
  have hip := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
  rw [zero_pow (show p-i ≠ 0 by omega), mul_zero, zero_mul]

theorem expandAt_const (p : ℕ) (f : Poly K) :
    constantCoeff (expandAt p C X f) = f := by
  have h : constantCoeff.comp (expandAt p C X) = RingHom.id (Poly K) := by
    apply MvPolynomial.ringHom_ext
    · intro u
      simp [expandAt]
    · intro s
      cases s <;> simp [expandAt, add, point, map_carry, carry_zero]
  exact DFunLike.congr_fun h f

theorem invariant_zero (p : ℕ) (f : Poly K) : invariantCoeff p 0 f = f :=
  expandAt_const p f

private theorem const_first (a : Slot) (F : Poly K) :
    constantCoeff (pderiv a F) = F.coeff (Finsupp.single a 1) := by
  rw [constantCoeff_eq, coeff_pderiv]
  simp

private theorem carry_first (hp : p.Prime) (s a : Slot) (U : K) :
    constantCoeff (pderiv a (carry p (C U) (X s))) =
      if s = a then -U^(p-1) else 0 := by
  rw [const_first, carry, coeff_neg, coeff_sum]
  have hp2 := hp.two_le
  have hcoef (i : ℕ) :
      (C U ^ i * X s ^ (p-i) * ((p.choose i / p : ℕ) : Poly K)).coeff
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

theorem first_var (hp : p.Prime) (hr : Row a b) (s : Slot) :
    constantCoeff (pderiv a (expandAt p C X (X s : Poly K))) = D p a b (X s) := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases s <;>
    simp [D, expandAt, add, point, carry_first hp]

theorem invariant_first [Fact p.Prime] (hr : Row a b) (f : Poly K) :
    invariantCoeff p (Finsupp.single a 1) f = D p a b f := by
  rw [invariantCoeff, ← const_first]
  induction f using MvPolynomial.induction_on with
  | C u => simp [expandAt, D]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg]
    simp only [D, map_add, mul_add]
    ring
  | mul_X f s hf =>
    rw [map_mul, pderiv_mul, map_add, map_mul, map_mul, hf, first_var Fact.out hr,
        expandAt_const, expandAt_const, D_mul]

end Singmaster.Contact.Elimination
