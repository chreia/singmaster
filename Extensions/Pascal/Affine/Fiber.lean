module

public import Pascal.Affine.Rect
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring

/-!
# Univariate fibers and their degree bounds
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial

variable {K : Type*} [Field K] {i j : Fin 2} {a b : ℕ}

def iter (i : Fin 2) : Poly K →+* Polynomial (Polynomial K) :=
  eval₂Hom (Polynomial.C.comp Polynomial.C) (fun l =>
    if l = i then Polynomial.C Polynomial.X else Polynomial.X)

def fiber (i : Fin 2) (z : K) : Poly K →+* Polynomial K :=
  (Polynomial.mapRingHom (Polynomial.evalRingHom z)).comp (iter i)

def lift (j : Fin 2) : Polynomial K →+* Poly K :=
  Polynomial.eval₂RingHom C (X j)

theorem iter_C (i : Fin 2) (x : K) : iter i (C x) = Polynomial.C (Polynomial.C x) := by
  simp [iter]

theorem iter_Xi (i : Fin 2) :
    iter i (X i : Poly K) = Polynomial.C Polynomial.X := by
  simp [iter]

theorem iter_Xj (h : i ≠ j) :
    iter i (X j : Poly K) = Polynomial.X := by
  simp [iter, h.symm]

theorem iter_coeff (h : i ≠ j) (f : Poly K) (x y : ℕ) :
    ((iter i f).coeff y).coeff x = f.coeff (bi i j x y) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]; rfl
  | monomial u c =>
    let v := u i
    let w := u j
    have he : u = bi i j v w := (bi_recover h u).symm
    have he' : bi i j v w = bi i j x y ↔ y = w ∧ x = v := by
      constructor
      · intro e
        constructor
        · simpa only [bi_j h] using congrArg (fun z : Fin 2 →₀ ℕ => z j) e.symm
        · simpa only [bi_i h] using congrArg (fun z : Fin 2 →₀ ℕ => z i) e.symm
      · rintro ⟨rfl,rfl⟩
        rfl
    have hm : monomial u c = C c * X i ^ v * X j ^ w := by
      rw [he, bi, monomial_add_single]
      rw [show Finsupp.single i v = (0 : Fin 2 →₀ ℕ) + Finsupp.single i v by simp,
        monomial_add_single]
      rfl
    rw [hm, map_mul, map_mul, map_pow, map_pow, iter_Xj h, iter_Xi, iter_C,
      ← map_pow, ← map_mul, Polynomial.coeff_C_mul_X_pow, ←hm, coeff_monomial, he]
    simp only [he']
    by_cases hy : y = w
    · simp only [hy, ite_true, Polynomial.coeff_C_mul_X_pow, true_and]
    · simp [hy]

theorem coeff_fiber (i : Fin 2) (z : K) (f : Poly K) (y : ℕ) :
    (fiber i z f).coeff y = ((iter i f).coeff y).eval z := by
  exact Polynomial.coeff_map _ _

theorem iter_coeff_bound (h : i ≠ j) (f : Poly K) (y : ℕ) :
    ((iter i f).coeff y).natDegree ≤ f.degreeOf i := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro x hx
  rw [iter_coeff h]
  by_contra hn
  have hle := monomial_le_degreeOf i (mem_support_iff.mpr hn)
  rw [bi_i h] at hle
  omega

theorem iter_coeff_zero (h : i ≠ j) (f : Poly K) {y : ℕ} (hy : f.degreeOf j < y) :
    (iter i f).coeff y = 0 := by
  ext x
  rw [iter_coeff h, Polynomial.coeff_zero]
  by_contra hn
  have hle := monomial_le_degreeOf j (mem_support_iff.mpr hn)
  rw [bi_j h] at hle
  omega

theorem iter_top_ne (h : i ≠ j) {f : Poly K} (hf : f ≠ 0) :
    (iter i f).coeff (f.degreeOf j) ≠ 0 := by
  have hs := support_nonempty.mpr hf
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup _ hs (fun e => e j)
  rw [degreeOf_eq_sup, heq]
  intro hz
  have hh := iter_coeff h f (e i) (e j)
  rw [bi_recover h, hz, Polynomial.coeff_zero] at hh
  exact mem_support_iff.mp he hh.symm

theorem fiber_bound (h : i ≠ j) (z : K) (f : Poly K) :
    (fiber i z f).natDegree ≤ f.degreeOf j := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro y hy
  rw [coeff_fiber, iter_coeff_zero h f hy, Polynomial.eval_zero]

theorem fiber_degree (h : i ≠ j) (z : K) {f : Poly K}
    (hz : ((iter i f).coeff (f.degreeOf j)).eval z ≠ 0) :
    fiber i z f ≠ 0 ∧ (fiber i z f).natDegree = f.degreeOf j := by
  rw [← coeff_fiber] at hz
  exact ⟨by intro he; simp [he] at hz,
    le_antisymm (fiber_bound h z f) (Polynomial.le_natDegree_of_ne_zero hz)⟩

@[simp] theorem fiber_C (i : Fin 2) (z x : K) :
    fiber i z (C x) = Polynomial.C x := by
  change Polynomial.map (Polynomial.evalRingHom z) (iter i (C x)) = _
  rw [iter_C, Polynomial.map_C]
  exact congrArg Polynomial.C Polynomial.eval_C

@[simp] theorem fiber_Xi (i : Fin 2) (z : K) :
    fiber i z (X i) = Polynomial.C z := by
  change Polynomial.map (Polynomial.evalRingHom z) (iter i (X i)) = _
  rw [iter_Xi, Polynomial.map_C]
  exact congrArg Polynomial.C Polynomial.eval_X

theorem fiber_Xj (h : i ≠ j) (z : K) :
    fiber i z (X j) = Polynomial.X := by
  change Polynomial.map (Polynomial.evalRingHom z) (iter i (X j)) = _
  rw [iter_Xj h, Polynomial.map_X]

@[simp] theorem lift_C (j : Fin 2) (x : K) :
    lift j (Polynomial.C x) = C x := by
  exact Polynomial.eval₂_C _ _

@[simp] theorem lift_X (j : Fin 2) :
    lift j (Polynomial.X : Polynomial K) = X j := by
  exact Polynomial.eval₂_X _ _

theorem fiber_lift (h : i ≠ j) (z : K) (P : Polynomial K) :
    fiber i z (lift j P) = P := by
  induction P using Polynomial.induction_on with
  | C x => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n x =>
    simp only [map_mul,map_pow,lift_X,lift_C,fiber_Xj h,fiber_C]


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

theorem sub_fiber_dvd (h : i ≠ j) (z : K) (P : Poly K) :
    X i - C z ∣ P - lift j (fiber i z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f l hf =>
    rw [map_mul, map_mul]
    have hl : l = i ∨ l = j := by omega
    rcases hl with rfl | rfl
    · rw [fiber_Xi, lift_C]
      rw [show f * X l - lift j (fiber l z f) * C z =
        (f - lift j (fiber l z f)) * X l + lift j (fiber l z f) * (X l - C z) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_left _ _)
    · rw [fiber_Xj h, lift_X, ← sub_mul]
      exact dvd_mul_of_dvd_left hf _

theorem div_fiber (h : i ≠ j) (z : K) {P : Poly K}
    (hi : P.degreeOf i ≤ a+1) (hj : P.degreeOf j ≤ b) (hz : fiber i z P = 0) :
    ∃ Q ∈ rect K i j a b, P = (X i - C z)*Q := by
  have hd := sub_fiber_dvd h z P
  rw [hz, map_zero, sub_zero] at hd
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨Q, ?_, hQ⟩
  by_cases hq : Q = 0
  · simp [rect, hq]
  have he : degreeOf i (X i - C z) = 1 := by
    rw [sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt, degreeOf_X_self]
    rw [degreeOf_neg, degreeOf_C, degreeOf_X_self]
    exact Nat.zero_lt_one
  have hn : X i - C z ≠ 0 := by
    intro hh
    simp [hh] at he
  rw [hQ, degreeOf_mul_eq hn hq, he] at hi
  rw [hQ, degreeOf_mul_eq hn hq] at hj
  exact ⟨by omega, by omega⟩

end Singmaster.Affine

