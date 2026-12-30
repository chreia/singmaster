module

public import Pascal.Packet.Shift

/-!
# Products of polynomial functionals

A family of linear functionals, one per channel, extends uniquely
to a functional with the expected product formula on polynomials
in disjoint channel variables.
-/

@[expose] public section

namespace Singmaster.Packet

open MvPolynomial

variable {I σ K : Type*} [CommRing K] [Fintype I]

/-- Evaluate a tensor product of linear functionals on the full polynomial. -/
noncomputable def scalar (L : I → MvPolynomial σ K →ₗ[K] K) :
    MvPolynomial (I × σ) K →ₗ[K] K :=
  (basisMonomials (I × σ) K).constr K
    (fun e => ∏ i, L i (monomial (e.curry i) 1))

theorem scalar_one_mono (L : I → MvPolynomial σ K →ₗ[K] K) (e : I × σ →₀ ℕ) :
    scalar L (monomial e 1) = ∏ i, L i (monomial (e.curry i) 1) := by
  unfold scalar
  simpa only [coe_basisMonomials] using
    (basisMonomials (I × σ) K).constr_basis K
      (fun v => ∏ i, L i (monomial (v.curry i) 1)) e

theorem scalar_mono (L : I → MvPolynomial σ K →ₗ[K] K) (e : I × σ →₀ ℕ) (r : K) :
    scalar L (monomial e r) = r * ∏ i, L i (monomial (e.curry i) 1) := by
  have he : monomial e r = r • (monomial e 1 : MvPolynomial (I × σ) K) := by
    rw [smul_eq_C_mul, C_mul_monomial, mul_one]
  rw [he, map_smul, scalar_one_mono, smul_eq_mul]

theorem scalar_apply (L : I → MvPolynomial σ K →ₗ[K] K) (F : MvPolynomial (I × σ) K) :
    scalar L F = ∑ e ∈ F.support, F.coeff e * ∏ i, L i (monomial (e.curry i) 1) := by
  conv_lhs => rw [← support_sum_monomial_coeff F, map_sum]
  exact Finset.sum_congr rfl fun _ _ => scalar_mono _ _ _

theorem scalar_C (L : I → MvPolynomial σ K →ₗ[K] K) (r : K) :
    scalar L (C r) = r * ∏ i, L i 1 := by
  change scalar L (monomial 0 r) = _
  have hz (i : I) : (0 : I × σ →₀ ℕ).curry i = 0 := by
    ext s; exact Finsupp.curry_apply _ _ _
  rw [scalar_mono]
  simp only [hz, monomial_zero', map_one]

variable [Fintype σ]

/-- Concatenate the monomial indices in all channels. -/
noncomputable def joined (v : I → (σ →₀ ℕ)) : I × σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun t => v t.1 t.2

@[simp] theorem joined_curry (v : I → (σ →₀ ℕ)) (i : I) :
    (joined v).curry i = v i := by
  ext s
  rw [Finsupp.curry_apply]
  rfl

private theorem finite_mono {τ : Type*} [Fintype τ] (e : τ →₀ ℕ) (a : K) :
      monomial e a = C a * ∏ t, X t ^ e t := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]

theorem joined_mono (v : I → (σ →₀ ℕ)) (r : I → K) :
    monomial (joined v) (∏ i, r i) = ∏ i, rename (Prod.mk i) (monomial (v i) (r i)) := by
  simp only [finite_mono, Fintype.prod_prod_type,
    map_mul, map_prod, map_pow, rename_C, rename_X, Finset.prod_mul_distrib]
  rfl

@[simp] theorem joined_self (e : I × σ →₀ ℕ) :
    joined (fun i => e.curry i) = e := by
  ext i
  rcases i with ⟨i,s⟩
  exact Finsupp.curry_apply _ _ _

theorem mono_product (e : I × σ →₀ ℕ) :
    (monomial e 1 : MvPolynomial (I × σ) K) =
      ∏ i, rename (Prod.mk i) (monomial (e.curry i) 1) := by
  simpa only [joined_self, Finset.prod_const_one] using
    joined_mono (fun i => e.curry i) (fun _ => (1 : K))

private theorem scalar_prod_mono (L : I → MvPolynomial σ K →ₗ[K] K)
    (v : I → (σ →₀ ℕ)) (r : I → K) :
    scalar L (∏ i, rename (Prod.mk i) (monomial (v i) (r i))) =
      ∏ i, L i (monomial (v i) (r i)) := by
  rw [← joined_mono, scalar_mono, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [joined_curry, ← smul_eq_mul, ← map_smul, smul_eq_C_mul, C_mul_monomial, mul_one]

theorem scalar_prod (L : I → MvPolynomial σ K →ₗ[K] K) (F : I → MvPolynomial σ K) :
    scalar L (∏ i, rename (Prod.mk i) (F i)) = ∏ i, L i (F i) := by
  classical
  let f (i : I) (k : (F i).support) := monomial k.val ((F i).coeff k.val)
  have he (i : I) : ∑ k : (F i).support, f i k = F i := by
    exact (Finset.sum_attach (F i).support
      (fun k => monomial k ((F i).coeff k))).trans (support_sum_monomial_coeff (F i))
  have hr (i : I) : rename (Prod.mk i) (F i) =
      ∑ k : (F i).support, rename (Prod.mk i) (f i k) := by rw [← map_sum, he]
  have hl (i : I) : L i (F i) = ∑ k : (F i).support, L i (f i k) := by rw [← map_sum, he]
  simp only [hr, hl, Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact scalar_prod_mono L (fun i => (t i).val) (fun i => (F i).coeff (t i).val)

section Channels

open Singmaster.Graph

variable {p D A : ℕ} {F : Channels I K} {bad : I → Prop}

theorem scalar_high (L : I → MvPolynomial Bool K →ₗ[K] K)
    (hL : ∀ i, ¬bad i → ∀ e : Bool →₀ ℕ, A < e false + p*e true → L i (monomial e 1) = 0)
    (h : High p A bad F) : scalar L F = 0 := by
  rw [scalar_apply]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨i,hi,hgt⟩ := h e he
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hL i hi _ hgt), mul_zero]

theorem scalar_shift [DecidablePred bad] (y : I → W p K)
    (L R : I → MvPolynomial Bool K →ₗ[K] K)
    (hL : ∀ i, ∀ e : Bool →₀ ℕ, e false + p*e true ≤ D →
      L i (monomial e 1) =
        R i (if bad i then monomial e 1 else shiftOne (y i) (monomial e 1)))
    (h : Split p D F) : scalar L F = scalar R (shift y bad F) := by
  rw [scalar_apply]
  conv_rhs => rw [← support_sum_monomial_coeff F, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hr : monomial e (F.coeff e) = F.coeff e • (monomial e 1 : Channels I K) := by
    rw [smul_eq_C_mul, C_mul_monomial, mul_one]
  have hs (a : K) (f : Channels I K) : shift y bad (a • f) = a • shift y bad f := by
    rw [smul_eq_C_mul, map_mul, shift_C, smul_eq_C_mul]
  rw [hr, hs, map_smul, smul_eq_mul, mono_product, map_prod]
  simp only [shift_place]
  rw [scalar_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => hL i _ (h e he i)

end Channels

end Singmaster.Packet

