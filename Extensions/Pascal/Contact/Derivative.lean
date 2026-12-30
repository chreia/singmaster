module

public import Pascal.Contact.Jets

/-!
# Invariant coefficients of the auxiliary polynomial

Extracting a coefficient of the second increment is invariant
differentiation followed by expansion in the first increment.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {p m n h₁ h₂ : ℕ} {K R : Type*} [CommRing K] [CommRing R]

/-- Taylor expansion at a Witt point after extending the coefficient ring. -/
noncomputable def expandAt (p : ℕ) (φ : K →+* R) (u : Point R) : Poly K →+* Poly R :=
  eval₂Hom (C.comp φ) (add p (C ∘ u) X)

/-- The coefficient of a Witt increment at a variable center. -/
noncomputable def invariantCoeff (p : ℕ) (i : Exponent) (f : Poly K) : Poly K :=
  (expandAt p C X f).coeff i

noncomputable def joinIndex (i j : Exponent) : Increment →₀ ℕ :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.symm (i,j)

theorem join_weight (p : ℕ) (i j : Exponent) :
    jetWeight p (joinIndex i j) = cost (slotWeight p) i + cost (slotWeight p) j := by
  rw [jetWeight, indexWeight, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp only [joinIndex, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr, incrementWeight, Sum.elim_inl,
    Sum.elim_inr, slot_univ]
  simp [cost]

/-- Regard the second increment as the outer variables and the first as coefficients. -/
noncomputable def splitJet : Jet R →+* Poly (Poly R) :=
  eval₂Hom (C.comp C) (Sum.elim (fun i => C (X i)) X)

theorem split_monomial (i j : Exponent) (a : R) :
    splitJet (monomial (joinIndex i j) a) = monomial j (monomial i a) := by
  rw [splitJet, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp only [joinIndex, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr, Sum.elim_inl, Sum.elim_inr,
    RingHom.comp_apply, monomial_eq, map_mul, mul_assoc]
  rw [Finsupp.prod_fintype i _ (by simp), Finsupp.prod_fintype j _ (by simp)]
  simp only [map_prod, map_pow]

theorem split_coeff (f : Jet R) (i j : Exponent) :
    ((splitJet f).coeff j).coeff i = f.coeff (joinIndex i j) := by
  conv_lhs => rw [← support_sum_monomial_coeff f, map_sum, coeff_sum, coeff_sum]
  conv_rhs => rw [← support_sum_monomial_coeff f, coeff_sum]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨⟨l,r⟩, hk⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective k
  change joinIndex l r = k at hk
  rw [← hk, split_monomial, coeff_monomial]
  have eq : joinIndex l r = joinIndex i j ↔ l = i ∧ r = j := by
    unfold joinIndex
    rw [Finsupp.sumFinsuppAddEquivProdFinsupp.symm.injective.eq_iff, Prod.mk.injEq]
  simp only [coeff_monomial, eq]
  by_cases hr : r = j <;> simp [coeff_monomial, hr]

theorem split_expansion (p : ℕ) (φ : K →+* R) (u : Point R) (f : Poly K) :
    splitJet (jet p φ u f) =
      MvPolynomial.map (expandAt p φ u) (expandAt p C X f) := by
  have h : splitJet.comp (jet p φ u) =
      (MvPolynomial.map (expandAt p φ u)).comp (expandAt p C X) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, splitJet, jet, expandAt, eval₂Hom_C, map_C]
    · intro s
      cases s <;> simp only [RingHom.comp_apply, splitJet, jet, expandAt, eval₂Hom_X',
        eval₂Hom_C, add, point, Function.comp_apply, map_add, map_carry, delta, xi,
        Sum.elim_inl, Sum.elim_inr, map_C, map_X]
  exact DFunLike.congr_fun h f

theorem jet_coeff (p : ℕ) (φ : K →+* R) (u : Point R) (f : Poly K) (i j : Exponent) :
    (expandAt p φ u (invariantCoeff p j f)).coeff i =
    (jet p φ u f).coeff (joinIndex i j) := by
  rw [← split_coeff, split_expansion, coeff_map]
  rfl

theorem ContactAt.derivative {a : Point K} {f : Poly K} (hf : ContactAt p a f)
    {R : Type} [CommRing R] [IsDomain R] [CharP R p] (φ : K →+* R)
    (g h : R) (hg : g ≠ 0) (u : Point R) (i j : Exponent)
    (hi : cost (slotWeight p) i ≤ p) (hj : cost (slotWeight p) j ≤ 8*p) :
    g^(382*p) ∣ (expandAt p φ (add p (φ ∘ a) (mul p g h u)) (invariantCoeff p j f)).coeff i := by
  rw [jet_coeff]
  exact hf φ g h hg u _ (by rw [join_weight]; omega)

end Singmaster.Contact

