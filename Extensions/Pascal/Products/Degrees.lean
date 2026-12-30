module

public import Pascal.Products.Rows

/-!
# The separate degree bounds

The largest cutoff after restoring the factorial factor is
(D+C+2) times the total length. Each ordinary variable has a fixed
individual multiplier given by M, N, e or e.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial Singmaster.Majority

variable {K : Type*} [CommRing K] {M N W e d k L u J C D x y : ℕ}
  {r₁ r₂ : Exp4 → Prop}

def sides (M N e : ℕ) : Fin 4 → ℕ := ![M,N,e,e]

theorem sides_pos (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (j : Fin 4) :
    0 < sides M N e j := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · exact hM
  · exact hN
  · exact he
  · exact he

theorem degree_monomials (K : Type*) [CommRing K] {rows : Exp4 → Prop}
    (s : Subtype rows) (j : Fin 4) : degreeOf j (monomials K rows s) ≤ s.1 j := by
  apply degreeOf_le_iff.mpr
  intro v hv
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hv)
  exact le_rfl

theorem degree_weighted (K : Type*) [CommRing K] {rows : Exp4 → Prop}
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    (s : Subtype rows) (hs : WeightedRow (weights4 M N e) d s.1)
    (hd : d ≤ W * scale4 M N e) (j : Fin 4) :
    degreeOf j (monomials K rows s) ≤ sides M N e j * W := by
  apply (degree_monomials K s j).trans
  obtain ⟨h₀, h₁, h₂, h₃⟩ := weighted_degrees hM hN he (hs.mono hd)
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem degree_P_le (K : Type*) [CommRing K] [Nontrivial K] (M N e : ℕ) (j : Fin 4) :
    degreeOf j (P M (X 0 : MvPolynomial (Fin 4) K)) ≤ sides M N e j := by
  have hb := box_inVar (0 : Fin 4) (P M (Polynomial.X : Polynomial K))
  rw [natDegree_P, map_P, inVar_X] at hb
  apply degreeOf_le_iff.mpr
  intro s hs
  apply (hb s hs j).trans
  by_cases hj : j = 0
  · subst j
    exact le_of_eq (Finsupp.single_eq_same)
  · rw [Finsupp.single_eq_of_ne hj]
    exact Nat.zero_le _

theorem degree_firstPoly (K : Type*) [CommRing K]
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    (s : Probe M N e L u C D) (j : Fin 4) :
    degreeOf j (firstPoly K (firstRows M N e L u D) (secondRows M N e L u C) s) ≤
      sides M N e j * ((D+C+2)*(L*u)) := by
  cases s with
  | inr => simp [firstPoly]
  | inl s =>
    exact degree_weighted K hM hN he s s.2 ((firstCut_upper _ _ _ _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))) j

theorem degree_secondPoly (K : Type*) [CommRing K] [Nontrivial K]
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    (s : Probe M N e L u C D) (j : Fin 4) :
    degreeOf j (secondPoly K M (exponent L k u J D)
      (firstRows M N e L u D) (secondRows M N e L u C) s) ≤
      sides M N e j * ((D+C+2)*(L*u)) := by
  cases s with
  | inl => simp [secondPoly]
  | inr s =>
    apply (degreeOf_mul_le _ _ _).trans
    have hp := (degreeOf_pow_le j _ (exponent L k u J D)).trans
      (Nat.mul_le_mul Budget.exponent_upper (degree_P_le K M N e j))
    have hs := degree_weighted K hM hN he s (d := (C+2)*(L*u)*scale4 M N e)
      (W := (C+2)*(L*u)) s.2 le_rfl j
    exact (Nat.add_le_add hp hs).trans_eq (by ring)

theorem degree_interpolation (K : Type*) [CommRing K]
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    (hx : x ≤ M) (hy : y ≤ N) (b : Budget L k u J C D)
    (s : Subtype (Row x y J)) (j : Fin 4) :
    degreeOf j (monomials K (Row x y J) s) ≤ sides M N e j * ((D+C+2)*(L*u)) := by
  apply degree_weighted K hM hN he s (s.2.weight (weights4_fits hx hy he)) _ j
  exact (selector_le_firstCut b _).trans ((firstCut_upper _ _ _ _).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))

end Singmaster.Products
