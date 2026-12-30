module

public import Pascal.Elimination.Control
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Recovering the bivariate eliminant

The polynomial left after differentiation has only p-divisible exponents
in the base slots. Dividing the exponents recovers an ordinary bivariate
polynomial, with one separate degree bound for each row.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p m n A : ℕ} {f : Poly K}

abbrev Plane (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K

/-- Substitute x^p and y^p in an ordinary bivariate polynomial. -/
def baseLift (p : ℕ) : Plane K →+* Poly K :=
  eval₂Hom C (fun i => if i = 0 then X x ^ p else X y ^ p)

@[simp] theorem baseLift_zero (p : ℕ) : baseLift p (X 0 : Plane K) = X x ^ p := by
  simp [baseLift]

@[simp] theorem baseLift_one (p : ℕ) : baseLift p (X 1 : Plane K) = X y ^ p := by
  simp [baseLift]

def baseExp (p : ℕ) (i : Exponent) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun t => if t = 0 then i x / p else i y / p)

@[simp] theorem baseExp_zero (p : ℕ) (i : Exponent) : baseExp p i 0 = i x / p := rfl
@[simp] theorem baseExp_one (p : ℕ) (i : Exponent) : baseExp p i 1 = i y / p := rfl

def ordinary (p : ℕ) (f : Poly K) : Plane K :=
  ∑ i ∈ f.support, monomial (baseExp p i) (f.coeff i)

theorem baseLift_ordinary [IsDomain K] [CharP K p]
    (h : Control p m n 0 A f) (hzero : ∀ t, pderiv t f = 0) :
    baseLift p (ordinary p f) = f := by
  unfold ordinary
  rw [map_sum]
  conv_rhs => rw [← support_sum_monomial_coeff f]
  apply Finset.sum_congr rfl
  intro i hi
  have hx := Nat.mul_div_cancel' (slot_dvd (hzero x) hi)
  have hy := Nat.mul_div_cancel' (slot_dvd (hzero y) hi)
  have hz := Nat.eq_zero_of_le_zero (h.supports hi).1
  have hw := Nat.eq_zero_of_le_zero (h.supports hi).2
  rw [baseLift, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    monomial_eq, Finsupp.prod_fintype _ _ (by simp), slot_univ]
  simp [← pow_mul, hx, hy, hz, hw]

theorem row_degrees (hm : 0 < m) (hn : 0 < n) (h : Control p m n 0 A f) :
    f.degreeOf x ≤ A*m*p ∧ f.degreeOf y ≤ A*n*p ∧ f.degreeOf z = 0 ∧ f.degreeOf w = 0 := by
  have hb (i : Exponent) (hi : i ∈ f.support) :
      i x * n + i y * m ≤ A*p*m*n := by
    have t := h.rows i hi
    simp only [cost, point, mul_comm n (i x), mul_comm m (i y)] at t
    omega
  refine ⟨degreeOf_le_iff.mpr ?_, degreeOf_le_iff.mpr ?_,
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hi => (h.supports hi).1),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hi => (h.supports hi).2)⟩
  · intro i hi
    apply Nat.le_of_mul_le_mul_right _ hn
    exact le_trans (Nat.le_add_right _ _) ((hb i hi).trans_eq (by ring))
  · intro i hi
    apply Nat.le_of_mul_le_mul_right _ hm
    exact le_trans (Nat.le_add_left _ _) ((hb i hi).trans_eq (by ring))

theorem ordinary_degrees (hp : 0 < p) (hm : 0 < m) (hn : 0 < n)
    (h : Control p m n 0 A f) :
    (ordinary p f).degreeOf 0 ≤ A*m ∧ (ordinary p f).degreeOf 1 ≤ A*n := by
  obtain ⟨hx, hy, _⟩ := row_degrees hm hn h
  have hd (a : Slot) (b : Fin 2) (c : ℕ) (hb : ∀ i, baseExp p i b = i a / p)
      (hc : f.degreeOf a ≤ c*p) : (ordinary p f).degreeOf b ≤ c := by
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro i hi
    rw [degreeOf_monomial_eq _ _ (mem_support_iff.mp hi), hb]
    apply Nat.le_of_mul_le_mul_right _ hp
    exact (Nat.div_mul_le_self _ _).trans ((monomial_le_degreeOf a hi).trans hc)
  exact ⟨hd x 0 _ (baseExp_zero p) hx, hd y 1 _ (baseExp_one p) hy⟩

end Singmaster.Contact.Elimination

end
