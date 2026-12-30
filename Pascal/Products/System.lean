module

public import Pascal.Products.LogPower

/-!
# Simultaneous arithmetic data for ordinary interpolation

The same two polynomial blocks and interpolation polynomials work at
all labels of the target and at every admissible helper modulus.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial Singmaster.Majority

variable {n m n' m' b b' r p q v t M N x y e L k u J C D a R K : ℕ}

/-- The size parameter for the integer matrix rectangle. -/
def rowConstant (r e L C D R : ℕ) : ℕ :=
  matrixConstant (r+1) e ((D+C+3)*L*R)

/-- The number of nodes and the degree restrictions are independent of the modulus. -/
structure OrdinaryShape (x y M N e L k u J C D c : ℕ) : Prop where
  finite : Finite (Probe M N e L u C D)
  shape :
    let d := Nat.card ((Fin x × Fin y) × Jet J)
    let z := Nat.card (Probe M N e L u C D)
    d ≤ z ∧ z ≤ c*d ∧
      (∏ j, (1 + 4*(sides M N e j*((D+C+2)*(L*u))))) ≤ c*d
  independent : LinearIndependent ℚ (monomials ℚ (Row x y J))
  one : ∃ s, monomials ℤ (Row x y J) s = 1
  disjoint : ∀ s : Probe M N e L u C D,
    firstPoly ℤ _ _ s = 0 ∨ secondPoly ℤ M (exponent L k u J D) _ _ s = 0
  degreeE : ∀ (s : Subtype (Row x y J)) j,
    degreeOf j (monomials ℤ _ s) ≤ sides M N e j * ((D+C+2)*(L*u))
  degreeS₁ : ∀ (s : Probe M N e L u C D) j,
    degreeOf j (firstPoly ℤ _ _ s) ≤ sides M N e j * ((D+C+2)*(L*u))
  degreeS₂ : ∀ (s : Probe M N e L u C D) j,
    degreeOf j (secondPoly ℤ M (exponent L k u J D) _ _ s) ≤ sides M N e j * ((D+C+2)*(L*u))

theorem ordinary_shape (hm : 0 < m) (hm' : 0 < m') (hr : 0 < r) (he : 0 < e)
    (budget : Budget L k u J C D) (hu : u ≤ R*(J+1)) :
    OrdinaryShape (m/r+1) (m'/r+1) (m+m/r) (m'+m'/r) e L k u J C D
      (rowConstant r e L C D R) := by
  have hM := Nat.add_pos_left hm (m/r)
  have hN := Nat.add_pos_left hm' (m'/r)
  have hx : m/r+1 ≤ m+m/r := by rw [Nat.add_comm m]; exact Nat.add_le_add_left hm _
  have hy : m'/r+1 ≤ m'+m'/r := by rw [Nat.add_comm m']; exact Nat.add_le_add_left hm' _
  have hu' : 0 < u := by have := budget.order_le; omega
  exact ⟨probe_finite hM hN he,
    common_dimension_bound hM hN he budget hx hy (window_card_le m hr)
      (window_card_le m' hr) (repeated_cut_le budget.blocks hu' hu),
    monomials_independent _ _, interpolation_one _ (Nat.succ_pos _) (Nat.succ_pos _) _,
    disjoint_rows _ _ _, degree_interpolation _ hM hN he hx hy budget,
    degree_firstPoly _ hM hN he, degree_secondPoly _ hM hN he⟩

abbrev Centers (x y : ℕ) := Grid (Fin x) (Fin y) ℤ

/-- Rank and height conditions at the common target. -/
structure OrdinaryTarget (g : Centers x y) (M N e L k u J C D a t : ℕ) : Prop where
  coordinates : ∀ i j, ((g.point i j).natAbs+1)^a ≤ t
  rank : g.RankOver ℚ M (exponent L k u J D) J
    (firstRows M N e L u D) (secondRows M N e L u C)
  size : g.TargetEstimates M N e L k u J C D a t
  nonzero : ∃ i : (Fin x × Fin y) × Jet J, ∃ s, g.secondEntry M N e L k u C D i s ≠ 0

theorem ordinary_target (h : Left t n m) (h' : Left t n' m')
    (w : Window n m b r) (w' : Window n' m' b' r) (he : 0 < e)
    (h₁ : 2*a+1 ≤ r) (h₂ : 2*e+1 ≤ r) (budget : Budget L k u J C D)
    (ha : 6*D ≤ a) :
    OrdinaryTarget (targetGrid h h' w.le w'.le ℤ) (m+b) (m'+b') e L k u J C D a t :=
  ⟨target_centers_small h h' w w' h₁, target_rankOver h h' w.le w'.le ℚ he budget,
    target_estimates h h' w w' he h₁ h₂ budget ha,
    Center.second_nonzero (targetRow h w.le) (targetRow h' w'.le) _ _ _ _ _ _ _⟩

/-- Rank, height and coordinate congruences at one helper. -/
structure OrdinaryHelper (g f : Centers x y) (M N e L k u J C D v t q : ℕ) : Prop where
  coordinates : ∀ i j, ((f.point i j).natAbs+1)^v ≤ t
  congruent : ∀ i j, f.point i j ≡ g.point i j [ZMOD (q : ℤ)]
  rank : f.RankOver ℚ M (exponent L k u J D) J
    (firstRows M N e L u D) (secondRows M N e L u C)
  size : f.HelperEstimates M N e L k u J C D (helperBase (max M N) q e)
  base : helperBase (max M N) q e ^ v ≤ t

theorem ordinary_helper (h : Left t n m) (h' : Left t n' m')
    (hb : b ≤ m) (hb' : b' ≤ m') (he : 0 < e)
    (hlo : bits t ≤ q) (hc : q.Coprime t)
    (budget : Budget L k u J C D) (hf : helperBase (max (m+b) (m'+b')) q e ^ v ≤ t) :
    OrdinaryHelper (targetGrid h h' hb hb' ℤ)
      (helperGrid h h' hb hb' ℤ ((Nat.succ_pos _).trans_le hlo) hc)
      (m+b) (m'+b') e L k u J C D v t q := by
  have hq : b < q := lt_of_lt_of_le (Nat.lt_succ_of_le (hb.trans h.index_le_log2)) hlo
  have hq' : b' < q := lt_of_lt_of_le (Nat.lt_succ_of_le (hb'.trans h'.index_le_log2)) hlo
  exact ⟨helper_centers_small h h' hb hb' (by omega) hc he hf,
    helper_int_modEq h h' hb hb' (by omega) hc,
    helper_rankOver h h' hb hb' ℚ hq hq' hc he budget,
    helper_estimates h h' hb hb' (by omega) hc he, hf⟩

end Singmaster.Products
