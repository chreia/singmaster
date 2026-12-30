module

public import Pascal.Hermite.Denominator

/-!
# Truncated geometric inverses over the integers
-/

@[expose] public section

noncomputable section

namespace Singmaster.Hermite

open Singmaster.Products Finset Polynomial

variable {ν m j i d : ℕ}

/-- Equality of Taylor data through order ν−1 at zero. -/
def Agree (ν : ℕ) (f g : ℤ[X]) : Prop := X^ν ∣ f-g

namespace Agree

variable {f g f' g' : ℤ[X]}

theorem coeff_eq (h : Agree ν f g) (hd : d < ν) : f.coeff d = g.coeff d := by
  have h₀ := X_pow_dvd_iff.mp h d hd
  rwa [coeff_sub, sub_eq_zero] at h₀

theorem of_coeff (h : ∀ k < ν, f.coeff k = g.coeff k) : Agree ν f g := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub, h k hk, sub_self]

theorem refl (ν : ℕ) (f : ℤ[X]) : Agree ν f f := of_coeff fun _ _ => rfl

theorem trans (h : Agree ν f g) (h' : Agree ν g f') : Agree ν f f' :=
  of_coeff fun _ hk => (h.coeff_eq hk).trans (h'.coeff_eq hk)

theorem times (h : Agree ν f g) (h' : Agree ν f' g') : Agree ν (f*f') (g*g') := by
  unfold Agree
  rw [show f*f'-g*g' = f*(f'-g')+(f-g)*g' by ring]
  exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_left h _)

theorem power (h : Agree ν f g) (r : ℕ) : Agree ν (f^r) (g^r) := by
  induction r with
  | zero => rw [pow_zero, pow_zero]; exact refl _ _
  | succ r ih => rw [pow_succ, pow_succ]; exact ih.times h

theorem product {ι : Type*} {s : Finset ι} {f g : ι → ℤ[X]}
    (h : ∀ i ∈ s, Agree ν (f i) (g i)) : Agree ν (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact refl _ _
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).times (ih fun j hj => h j (mem_insert_of_mem hj))

end Agree

def scale (M : ℤ) : ℤ[X] →+* ℤ[X] := compRingHom (C M * X)

@[simp] theorem scale_X (M : ℤ) : scale M X = C M * X := X_comp

@[simp] theorem scale_C (M a : ℤ) : scale M (C a) = C a := C_comp

theorem coeff_scale (M : ℤ) (f : ℤ[X]) (d : ℕ) :
    (scale M f).coeff d = f.coeff d * M ^ d := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, coeff_add, hf, hg, coeff_add, add_mul]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, scale_C, map_pow, scale_X, mul_pow,
      ← map_pow, ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial,
      C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split
    next he => subst k; rfl
    next => simp

theorem Agree.of_scale {M : ℤ} (hM : M ≠ 0) {f g : ℤ[X]}
    (h : Agree ν (scale M f) (scale M g)) : Agree ν f g := by
  apply of_coeff
  intro k hk
  have hh := h.coeff_eq hk
  rw [coeff_scale, coeff_scale] at hh
  exact mul_right_cancel₀ (pow_ne_zero _ hM) hh

/-- A truncated geometric series with integral slope. -/
def series (a : ℤ) (ν : ℕ) : ℤ[X] := ∑ k ∈ range ν, (C (-a)*X)^k

theorem series_spec (a : ℤ) (ν : ℕ) : Agree ν ((1+C a*X)*series a ν) 1 := by
  unfold Agree series
  rw [mul_comm, show 1+C a*X = 1-C (-a)*X by rw [map_neg, neg_mul, sub_neg_eq_add],
    geom_sum_mul_neg, sub_right_comm, sub_self, zero_sub, dvd_neg, mul_pow]
  exact dvd_mul_left _ _

theorem coeff_series (a : ℤ) (ν k : ℕ) :
    (series a ν).coeff k = if k < ν then (-a)^k else 0 := by
  simp only [series, finsetSum_coeff, mul_pow, ← map_pow, C_mul_X_pow_eq_monomial,
    coeff_monomial, Finsupp.single_apply]
  simp [Finset.sum_ite_eq', Finset.mem_range]

/-- The direct and inverse series for all differences at node j. -/
def direct (m j : ℕ) : ℤ[X] :=
  ∏ i ∈ (range m).erase j, (1+C (slope m j i)*X)

def inverse (m j ν : ℕ) : ℤ[X] :=
  (∏ i ∈ (range m).erase j, series (slope m j i) ν)^ν

theorem inverse_spec (m j ν : ℕ) : Agree ν (direct m j ^ ν * inverse m j ν) 1 := by
  rw [direct, inverse, ← mul_pow, ← prod_mul_distrib]
  have h : Agree ν
      (∏ i ∈ (range m).erase j, (1+C (slope m j i)*X)*series (slope m j i) ν)
      (∏ _i ∈ (range m).erase j, (1 : ℤ[X])) :=
    Agree.product fun i _ => series_spec _ _
  simpa using h.power ν

end Singmaster.Hermite
