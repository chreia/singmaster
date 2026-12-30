module

public import Pascal.Products.Interpolation
public import Pascal.Products.Divisibility

/-!
# Ordinary jets and univariate factors

Agreement of coefficients through a given total degree is preserved by
products. Univariate Hermite interpolation can therefore be used in a
single coordinate of a multivariate polynomial.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial

variable {σ R : Type*} [CommRing R] {J : ℕ}
  {F G H L : MvPolynomial σ R}

/-- Two polynomials determine the same jet of total order J at the origin. -/
def Agree (J : ℕ) (F G : MvPolynomial σ R) : Prop :=
  ∀ i : σ →₀ ℕ, i.degree ≤ J → F.coeff i = G.coeff i

@[refl] theorem Agree.refl (F : MvPolynomial σ R) : Agree J F F :=
  fun _ _ => rfl

theorem Agree.mul (h₁ : Agree J F G) (h₂ : Agree J H L) :
    Agree J (F * H) (G * L) := by
  classical
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ hab
  have he : a + b = i := Finset.mem_antidiagonal.mp hab
  rw [← he, map_add] at hi
  exact congrArg₂ (· * ·) (h₁ a (by omega)) (h₂ b (by omega))

/-- Embed a univariate polynomial in the coordinate j. -/
noncomputable def inVar (j : σ) : Polynomial R →+* MvPolynomial σ R :=
  Polynomial.eval₂RingHom C (X j)

@[simp] theorem inVar_C (j : σ) (c : R) :
    inVar j (Polynomial.C c) = C c :=
  Polynomial.eval₂_C _ _

@[simp] theorem inVar_X (j : σ) :
    inVar (R := R) j Polynomial.X = X j :=
  Polynomial.eval₂_X _ _

@[simp] theorem inVar_monomial (j : σ) (n : ℕ) (c : R) :
    inVar j (Polynomial.monomial n c) = monomial (Finsupp.single j n) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, inVar_C, inVar_X,
    C_mul_X_pow_eq_monomial]

theorem shift_inVar (z : σ → R) (j : σ) (f : Polynomial R) :
    shift z (inVar j f) = inVar j (translate (z j) f) := by
  have he : (shift z).comp (inVar j) = (inVar j).comp (translate (z j)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [translate_apply]
    · simp [translate_apply]
  exact DFunLike.congr_fun he f

theorem agree_inVar (j : σ) {f g : Polynomial R}
    (h : ∀ k, k ≤ J → f.coeff k = g.coeff k) :
    Agree J (inVar j f) (inVar j g) := by
  have hd : Polynomial.X^(J+1) ∣ f - g := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro k hk
    rw [Polynomial.coeff_sub, h k (by omega), sub_self]
  have he := map_dvd (inVar j) hd
  rw [map_pow, inVar_X, map_sub] at he
  intro i hi
  have hz := pow_dvd_coeff_of_dvd (t := (0 : R)) (F := X j) (by simp) he hi
  simpa [coeff_sub, sub_eq_zero] using hz

/-- A box bound records separate upper bounds for the degrees of the variables. -/
def BoxBound (u : σ →₀ ℕ) (F : MvPolynomial σ R) : Prop :=
  ∀ i ∈ F.support, i ≤ u

theorem BoxBound.mul {u v : σ →₀ ℕ} (hF : BoxBound u F) (hG : BoxBound v G) :
    BoxBound (u + v) (F * G) := by
  classical
  intro i hi
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul F G hi)
  exact add_le_add (hF a ha) (hG b hb)

theorem box_inVar (j : σ) (f : Polynomial R) :
    BoxBound (Finsupp.single j f.natDegree) (inVar j f) := by
  classical
  intro i hi
  have he := Polynomial.sum_monomial_eq f
  rw [Polynomial.sum_def] at he
  rw [← he, map_sum] at hi
  obtain ⟨k, hk, hi⟩ := Finset.mem_biUnion.mp (support_sum hi)
  rw [inVar_monomial] at hi
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hi)
  exact Finsupp.single_le_single.mpr (Polynomial.le_natDegree_of_mem_supp k hk)

theorem box_translated_power {K : Type*} [Field K] (j : σ) (x : K) (n : ℕ) :
    BoxBound (Finsupp.single j n) ((X j - C x)^n) := by
  have h := box_inVar j ((Polynomial.X - Polynomial.C x)^n)
  simpa only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Nat.mul_one,
    one_mul, map_pow, map_sub, inVar_X, inVar_C] using h

end Singmaster.Products
