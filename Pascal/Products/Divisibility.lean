module

public import Pascal.Products.Roots
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Weight

/-!
# Divisibility of ordinary Taylor coefficients

If t divides the constant term of F, every term of degree at most J in
F^k G keeps at least k-J factors of t. This applies over the integers
at a target and over a polynomial coefficient ring before specialization.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial

variable {σ R : Type*}

section Semiring

variable [CommSemiring R]

theorem pow_dvd_coeff_pow_mul {t : R} {F : MvPolynomial σ R} (ht : t ∣ F.constantCoeff)
    (k : ℕ) (G : MvPolynomial σ R) (i : σ →₀ ℕ) :
    t^(k - i.degree) ∣ (F^k * G).coeff i := by
  classical
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨j,l⟩ hjl
    obtain rfl : j + l = i := Finset.mem_antidiagonal.mp hjl
    rw [map_add]
    by_cases hj : j = 0
    · subst j
      have h := mul_dvd_mul ht (ih l)
      rw [← pow_succ'] at h
      exact (pow_dvd_pow t (by simp; omega : k + 1 - (Finsupp.degree (0 : σ →₀ ℕ) +
        l.degree) ≤ (k - l.degree) + 1)).trans h
    · have hp : 0 < j.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff j).mp hj)
      exact dvd_mul_of_dvd_right
        ((pow_dvd_pow t (by omega : k + 1 - (j.degree + l.degree) ≤ k - l.degree)).trans
          (ih l)) _

theorem pow_dvd_coeff_of_dvd {t : R} {F G : MvPolynomial σ R}
    (ht : t ∣ F.constantCoeff) {k J : ℕ} (hd : F^k ∣ G)
    {i : σ →₀ ℕ} (hi : i.degree ≤ J) : t^(k-J) ∣ G.coeff i := by
  obtain ⟨U, rfl⟩ := hd
  exact (pow_dvd_pow t (Nat.sub_le_sub_left hi k)).trans (pow_dvd_coeff_pow_mul ht k U i)

/-- Ordinary translation by a center. -/
noncomputable def shift (z : σ → R) : MvPolynomial σ R →+* MvPolynomial σ R :=
  eval₂Hom C (fun j => X j + C (z j))

@[simp] theorem shift_X (z : σ → R) (j : σ) : shift z (X j) = X j + C (z j) :=
  eval₂Hom_X' _ _ _

@[simp] theorem shift_C (z : σ → R) (a : R) : shift z (C a) = C a :=
  eval₂Hom_C _ _ _

theorem constantCoeff_shift (z : σ → R) (F : MvPolynomial σ R) :
    (shift z F).constantCoeff = eval z F := by
  have he : constantCoeff.comp (shift z) = eval z := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact DFunLike.congr_fun he F

theorem pow_dvd_taylor {z : σ → R} {t : R} {F G : MvPolynomial σ R}
    (ht : t ∣ eval z F) {k J : ℕ} (hd : F^k ∣ G)
    {i : σ →₀ ℕ} (hi : i.degree ≤ J) : t^(k-J) ∣ (shift z G).coeff i := by
  have he := map_dvd (shift z) hd
  rw [map_pow] at he
  exact pow_dvd_coeff_of_dvd (F := shift z F)
    (by rwa [constantCoeff_shift]) he hi

end Semiring

section Ring

variable [CommRing R]

theorem pow_dvd_taylor_P (j : σ) {M k J : ℕ} (G : MvPolynomial σ R)
    (z : σ → R) {t : R} (ht : t ∣ P M (z j))
    {i : σ →₀ ℕ} (hi : i.degree ≤ J) :
    t^(k-J) ∣ (shift z (P M (X j) ^ k * G)).coeff i := by
  refine pow_dvd_taylor (F := P M (X j)) (k := k) ?_ (dvd_mul_right _ _) hi
  rwa [map_P, eval_X]

/-- The integral Taylor entries in the second block retain the stated power. -/
theorem Center.second_block_dvd {t M : ℕ} (c : Center t M) (j : σ)
    (z : σ → R) (hz : z j = (c.x : R)) (D T J : ℕ)
    (G : MvPolynomial σ R) {i : σ →₀ ℕ} (hi : i.degree ≤ J) :
    (t : R)^(D*T-3*J) ∣ (shift z (P M (X j)^(D*T-2*J) * G)).coeff i := by
  rw [show D*T-3*J = D*T-2*J-J by omega]
  exact pow_dvd_taylor_P j G z (by rw [hz, c.P_eq]; exact dvd_mul_right _ _) hi

/-- Before evaluation the ordinary part keeps the entire truncated polynomial factor. -/
theorem polynomial_factor_dvd {τ : Type*} (z : σ → MvPolynomial τ R) (j : σ)
    (M D T J : ℕ) (G : MvPolynomial σ (MvPolynomial τ R))
    {i : σ →₀ ℕ} (hi : i.degree ≤ 2*J) :
    P M (z j)^(D*T-2*J) ∣ (shift z (P M (X j)^(D*T) * G)).coeff i :=
  pow_dvd_taylor_P j G z dvd_rfl hi

end Ring

end Singmaster.Products
