module

public import Pascal.Affine.Eliminant
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Division by the pure-coordinate eliminant

Only polynomials supported on the first coordinate need to be reduced
modulo the relatively prime pair. Dividing by the eliminant and then
by the first polynomial bounds both degrees separately.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial

variable {K : Type*} [Field K] {i j : Fin 2} {a b c d : ℕ}

def lift (j : Fin 2) : Polynomial K →+* Poly K :=
  Polynomial.eval₂RingHom C (X j)

@[simp] theorem lift_C (j : Fin 2) (x : K) :
    lift j (Polynomial.C x) = C x := by
  exact Polynomial.eval₂_C _ _

@[simp] theorem lift_X (j : Fin 2) :
    lift j (Polynomial.X : Polynomial K) = X j := by
  exact Polynomial.eval₂_X _ _

theorem lift_bounds (h : i ≠ j) (P : Polynomial K) :
    (lift j P).degreeOf i = 0 ∧ (lift j P).degreeOf j ≤ P.natDegree := by
  have hb (l : Fin 2) :
      (lift j P).degreeOf l ≤ P.natDegree * degreeOf l (X j : Poly K) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, map_sum]
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro q hq
    rw [map_mul, lift_C, map_pow, lift_X]
    exact (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hq))))
  constructor
  · apply Nat.eq_zero_of_le_zero
    simpa only [degreeOf_X_of_ne h, mul_zero] using hb i
  · simpa only [degreeOf_X_self, mul_one] using hb j

theorem project (h : i ≠ j) (F : Poly K) (hF : F.degreeOf j = 0) :
    ∃ H : Polynomial K, F = lift i H ∧ H.natDegree ≤ F.degreeOf i := by
  let V (e : Fin 2 →₀ ℕ) := Polynomial.C (F.coeff e) * Polynomial.X ^ e i
  refine ⟨∑ e ∈ F.support, V e, ?_, ?_⟩
  · conv_lhs => rw [F.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hj : e j = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf j he).trans hF.le)
    unfold V
    rw [map_mul, lift_C, map_pow, lift_X]
    have hem : Finsupp.single i (e i) = e := by
      simpa only [bi, hj, Finsupp.single_zero, add_zero] using bi_recover h e
    rw [X_pow_eq_monomial, C_mul_monomial, hem, mul_one]
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro e he
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
      (monomial_le_degreeOf i he))

theorem mod_bound (u : Polynomial K) {A : Polynomial K} (ha : A ≠ 0) :
    (u % A).natDegree ≤ A.natDegree := by
  by_cases hh : A.natDegree = 0
  · have hu : IsUnit A := by
      have he := Polynomial.eq_C_of_natDegree_eq_zero hh
      rw [he] at ha ⊢
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp ha))
    rw [EuclideanDomain.mod_eq_zero.mpr hu.dvd, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  exact (Polynomial.natDegree_mod_lt _ hh).le

/-- Division on the second axis preserves the degree bound on the first. -/
theorem divide (h : i ≠ j) {A : Polynomial K} (ha : A ≠ 0) (f : Poly K) :
    ∃ r q : Poly K, f = r + lift i A * q ∧
      r.degreeOf i ≤ A.natDegree ∧ r.degreeOf j ≤ f.degreeOf j := by
  let t (e : Fin 2 →₀ ℕ) := (Polynomial.X : Polynomial K) ^ e i
  let V (e : Fin 2 →₀ ℕ) := C (f.coeff e) * X j ^ (e j)
  let R (e : Fin 2 →₀ ℕ) := lift i (t e % A) * V e
  let Q (e : Fin 2 →₀ ℕ) := lift i (t e / A) * V e
  refine ⟨∑ e ∈ f.support, R e, ∑ e ∈ f.support, Q e, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    conv_lhs => rw [f.as_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hm : monomial e (f.coeff e) = C (f.coeff e) * X i ^ (e i) * X j ^ (e j) := by
      generalize f.coeff e = c
      conv_lhs => rw [← bi_recover h e]
      rw [bi, monomial_add_single,
        show Finsupp.single i (e i) = (0 : Fin 2 →₀ ℕ) + Finsupp.single i (e i) by simp,
        monomial_add_single]
      rfl
    rw [hm]
    unfold R Q
    rw [← mul_assoc (lift i A), ← add_mul, ← map_mul, ← map_add]
    have hh := EuclideanDomain.mod_add_div (t e) A
    change _ = lift i (t e % A + A * (t e / A)) * _
    rw [hh]
    unfold t V
    rw [map_pow, lift_X]
    ac_rfl
  · apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro e _
    have he : (V e).degreeOf i = 0 := Nat.eq_zero_of_le_zero
      ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_pow_of_ne _ h).le)
    exact (degreeOf_mul_le i _ _).trans (by
      rw [he, add_zero]
      exact (lift_bounds h.symm _).2.trans (mod_bound (t e) ha))
  · apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro e he
    unfold R
    apply (degreeOf_mul_le _ _ _).trans
    rw [(lift_bounds h.symm _).1, zero_add]
    exact (degreeOf_C_mul_le _ _ _).trans
      ((degreeOf_X_self_pow _ _).le.trans (monomial_le_degreeOf _ he))

/-- Reduce a pure first-coordinate polynomial modulo the two generators. -/
theorem representative [Fintype K] (h : i ≠ j)
    {f g : Poly K} (hf : f ≠ 0) (hcop : IsRelPrime f g)
    (ha : f.degreeOf i ≤ a) (hc : g.degreeOf i ≤ a)
    (P : Poly K) (hp : P.degreeOf j = 0) :
    ∃ q u v : Poly K, q.degreeOf i ≤ a ∧ q.degreeOf j ≤ f.degreeOf j + g.degreeOf j ∧
      P-q = f*u + g*v := by
  obtain ⟨U, V, hne, hz, hU, hV⟩ := eliminate h hf hcop ha hc rfl rfl
  obtain ⟨H, he, hh⟩ := project h _ hz
  have hH : H ≠ 0 := fun he' => hne (by rw [he, he', map_zero])
  obtain ⟨R, u, hR, hr, hr'⟩ := divide h hH (U*P)
  obtain ⟨S, v, hS, hs, hs'⟩ := divide h hH (V*P)
  let q := P - (f*u + g*v)
  refine ⟨q, u, v, ?_, ?_, by exact sub_sub_cancel _ _⟩
  all_goals
    have hq : (f*U + g*V)*q = f*R + g*S := by
      have hr₀ : R = U*P - (f*U+g*V)*u := by rw [he, hR, add_sub_cancel_right]
      have hs₀ : S = V*P - (f*U+g*V)*v := by rw [he, hS, add_sub_cancel_right]
      unfold q
      rw [hr₀, hs₀]
      ring
    by_cases qz : q = 0
    · simp [qz]
  · have hi := degreeOf_add_le i (f*R) (g*S)
    rw [← hq, degreeOf_mul_eq hne qz] at hi
    have hfr := (degreeOf_mul_le i f R).trans (Nat.add_le_add ha hr)
    have hgs := (degreeOf_mul_le i g S).trans (Nat.add_le_add hc hs)
    omega
  · have hj := degreeOf_add_le j (f*R) (g*S)
    rw [← hq, degreeOf_mul_eq hne qz] at hj
    have hfr := degreeOf_mul_le j f R
    have hgs := degreeOf_mul_le j g S
    have hu := degreeOf_mul_le j U P
    have hv := degreeOf_mul_le j V P
    omega

theorem lift_injective (i : Fin 2) : Function.Injective (lift (K := K) i) := by
  let R : Poly K →+* Polynomial K := eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  have h : Function.LeftInverse R (lift i) := by
    intro P
    induction P using Polynomial.induction_on with
    | C u => simp [R]
    | add p q h g => rw [map_add, map_add, h, g]
    | monomial n u => simp [R]
  exact h.injective

end Singmaster.Affine
end
