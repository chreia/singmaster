module

public import Pascal.Products.Dimensions

/-!
# The ordinary polynomial rows

The operator columns used in the rank and height lemmas are exactly the
Taylor coefficients of the following three families of polynomials.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial Singmaster.Majority

variable {A B K : Type*} {x y M N e J k : ℕ} {r₁ r₂ : Exp4 → Prop}

/-- A monomial row family, including the ordinary interpolation rows. -/
noncomputable def monomials (K : Type*) [CommRing K] (rows : Exp4 → Prop)
    (s : Subtype rows) : MvPolynomial (Fin 4) K :=
  monomial s.1 1

noncomputable def firstPoly (K : Type*) [CommRing K] (r₁ r₂ : Exp4 → Prop) :
    Subtype r₁ ⊕ Subtype r₂ → MvPolynomial (Fin 4) K :=
  Sum.elim (monomials K r₁) 0

noncomputable def secondPoly (K : Type*) [CommRing K] (M k : ℕ) (r₁ r₂ : Exp4 → Prop) :
    Subtype r₁ ⊕ Subtype r₂ → MvPolynomial (Fin 4) K :=
  Sum.elim 0 (fun s => P M (X 0)^k * monomials K r₂ s)

theorem monomials_independent (K : Type*) [CommRing K] (rows : Exp4 → Prop) :
    LinearIndependent K (monomials K rows) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s f he i hi
  have h := congrArg (fun F : MvPolynomial (Fin 4) K => F.coeff i.1) he
  change (∑ j ∈ s, f j • monomials K rows j).coeff i.1 = _ at h
  rw [coeff_sum, Finset.sum_eq_single_of_mem i hi] at h
  · simpa [monomials, coeff_smul, coeff_monomial] using h
  · intro j _ hji
    have hn : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
    simp [monomials, coeff_monomial, hn]

theorem zero_row (hx : 0 < x) (hy : 0 < y) (J : ℕ) : Row x y J 0 := by
  exact ⟨Nat.mul_pos hx (Nat.succ_pos _), Nat.mul_pos hy (Nat.succ_pos _), Nat.zero_le _⟩

theorem interpolation_one (K : Type*) [CommRing K] (hx : 0 < x) (hy : 0 < y) (J : ℕ) :
    ∃ s, monomials K (Row x y J) s = 1 := by
  refine ⟨⟨0, zero_row hx hy J⟩, ?_⟩
  change (monomial 0 (1 : K) : MvPolynomial (Fin 4) K) = 1
  rw [monomial_zero', map_one]

theorem disjoint_rows (K : Type*) [CommRing K] (M k : ℕ) (s : Subtype r₁ ⊕ Subtype r₂) :
    firstPoly K r₁ r₂ s = 0 ∨ secondPoly K M k r₁ r₂ s = 0 := by
  cases s with
  | inl => exact Or.inr rfl
  | inr => exact Or.inl rfl

namespace Grid

variable [CommRing K] (g : Grid A B K)

theorem columns_eq (rows : Exp4 → Prop) (i : (A × B) × Jet J) (s : Subtype rows) :
    g.columns J 1 rows i s = (shift (g.point i.1) (monomials K rows s)).coeff i.2.1 := by
  rw [columns, one_mul, monomials]

theorem S₁_eq (i : (A × B) × Jet J) (s : Subtype r₁ ⊕ Subtype r₂) :
    g.S₁ J r₁ r₂ i s = (shift (g.point i.1) (firstPoly K r₁ r₂ s)).coeff i.2.1 := by
  cases s with
  | inl s => exact g.columns_eq _ _ s
  | inr => simp [S₁, firstPoly]

theorem S₂_eq (i : (A × B) × Jet J) (s : Subtype r₁ ⊕ Subtype r₂) :
    g.S₂ M k J r₁ r₂ i s = (shift (g.point i.1) (secondPoly K M k r₁ r₂ s)).coeff i.2.1 := by
  cases s with
  | inl => simp [S₂, secondPoly]
  | inr => rfl

end Grid

end Singmaster.Products
