module

public import Pascal.Products.DimensionBounds

/-!
# Bounds for the entire integral matrices

The gcd of all entries of the second matrix is positive, since its
constant-order column at a zero exponent is nonzero. It retains the
full divisibility saving against the maximum entry of the first matrix.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial Singmaster.Majority

section Matrix

variable {I P : Type*} [Fintype I] [Fintype P]

noncomputable def entryMax (F : I → P → ℤ) : ℕ :=
  Finset.univ.sup (fun i : I × P => (F i.1 i.2).natAbs)

noncomputable def entryGcd (F : I → P → ℤ) : ℕ :=
  Finset.univ.gcd (fun i : I × P => (F i.1 i.2).natAbs)

theorem entryMax_le {F : I → P → ℤ} {h : ℕ} (hf : ∀ i p, (F i p).natAbs ≤ h) :
    entryMax F ≤ h :=
  Finset.sup_le (fun i _ => hf i.1 i.2)

theorem entryMax_eq {F : I → P → ℤ} (hne : ∃ i p, F i p ≠ 0) :
    ∃ i p, entryMax F = (F i p).natAbs := by
  obtain ⟨i, p, _⟩ := hne
  obtain ⟨z, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ
    (show (Finset.univ : Finset (I × P)).Nonempty from ⟨(i,p), Finset.mem_univ _⟩)
    (fun z => (F z.1 z.2).natAbs)
  exact ⟨z.1, z.2, he⟩

theorem entryMax_pos {F : I → P → ℤ} (hne : ∃ i p, F i p ≠ 0) : 0 < entryMax F := by
  obtain ⟨i, p, hi⟩ := hne
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi))
    (Finset.le_sup (f := fun z : I × P => (F z.1 z.2).natAbs) (Finset.mem_univ (i,p)))

theorem entryGcd_pos {F : I → P → ℤ} (hne : ∃ i p, F i p ≠ 0) : 0 < entryGcd F := by
  obtain ⟨i, p, hi⟩ := hne
  exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr
    ⟨(i,p), Finset.mem_univ _, Int.natAbs_ne_zero.mpr hi⟩)

theorem dvd_entryGcd {F : I → P → ℤ} {t d : ℕ}
    (h : ∀ i p, (t : ℤ)^d ∣ F i p) : t^d ∣ entryGcd F := by
  apply Finset.dvd_gcd
  intro i _
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using
    (Int.natAbs_dvd_natAbs.mpr (h i.1 i.2))

end Matrix

variable {A B : Type*} {t M N L k u J C D e a H : ℕ}

theorem first_zero (M N e L u D : ℕ) : firstRows M N e L u D 0 := by
  simp [firstRows, WeightedRow]

theorem second_zero (M N e L u C : ℕ) : secondRows M N e L u C 0 := by
  simp [secondRows, WeightedRow]

def zeroJet (J : ℕ) : Jet J := ⟨0, by simp⟩

theorem Grid.first_nonzero [Nonempty A] [Nonempty B] (g : Grid A B ℤ)
    (M N e L u J C D : ℕ) :
    ∃ i : (A × B) × Jet J, ∃ p, g.firstEntry M N e L u C D i p ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨((a,b), zeroJet J), Sum.inl ⟨0, first_zero _ _ _ _ _ _⟩, ?_⟩
  change (shift (g.point (a,b)) (1 * monomial 0 1)).coeff 0 ≠ 0
  rw [← constantCoeff_eq, constantCoeff_shift, monomial_zero', map_one, one_mul, map_one]
  exact one_ne_zero

theorem Center.second_nonzero [Nonempty A] [Nonempty B] (c : A → Center t M)
    (f : B → Center t N) (e L k u J C D : ℕ) :
    ∃ i : (A × B) × Jet J, ∃ p, (grid ℤ c f).secondEntry M N e L k u C D i p ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨((a,b), zeroJet J), Sum.inr ⟨0, second_zero _ _ _ _ _ _⟩, ?_⟩
  change (shift ((grid ℤ c f).point (a,b))
    (P M (X 0)^(exponent L k u J D) * monomial 0 1)).coeff 0 ≠ 0
  rw [← constantCoeff_eq, constantCoeff_shift, monomial_zero', map_one, mul_one,
    map_pow, map_P, eval_X]
  exact pow_ne_zero _ ((c a).P_ne_zero ℤ)

namespace Grid

variable [Fintype A] [Fintype B] (g : Grid A B ℤ)

noncomputable def interpolationMax (J : ℕ) :=
  entryMax (g.columns J 1 (Row (Fintype.card A) (Fintype.card B) J))

theorem TargetEstimates.matrix_bounds [Fintype (Probe M N e L u C D)] [Nonempty A] [Nonempty B]
    (h : g.TargetEstimates M N e L k u J C D a t)
    (hne : ∃ i : (A × B) × Jet J, ∃ p, g.secondEntry M N e L k u C D i p ≠ 0) :
    let F := fun i : (A × B) × Jet J => g.firstEntry M N e L u C D i
    let G := fun i : (A × B) × Jet J => g.secondEntry M N e L k u C D i
    0 < entryMax F ∧ 0 < entryGcd G ∧
    entryMax F ^ 6 ≤ t^((6*D-5)*(L*u)) ∧
    entryMax G ≤ t^(2*(D+C+2)*(L*u)) ∧
    t^(exponent L k u J D-J) ∣ entryGcd G ∧
    entryMax F ^ 30 * t^(7*(L*u)) ≤ entryGcd G ^ 30 := by
  have hfirst := g.first_nonzero M N e L u J C D
  have hd := dvd_entryGcd h.divisor
  have hg := entryGcd_pos hne
  obtain ⟨i,p,he⟩ := entryMax_eq hfirst
  refine ⟨entryMax_pos hfirst, hg, ?_, entryMax_le h.second, hd, ?_⟩
  · rw [he]
    exact h.first i p
  · rw [he]
    exact (h.saving i p).trans (Nat.pow_le_pow_left (Nat.le_of_dvd hg hd) _)

theorem interpolation_nonzero [Nonempty A] [Nonempty B] (J : ℕ) :
    ∃ i : (A × B) × Jet J, ∃ p,
      g.columns J 1 (Row (Fintype.card A) (Fintype.card B) J) i p ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨s, hs⟩ := interpolation_one ℤ (Fintype.card_pos (α := A))
    (Fintype.card_pos (α := B)) J
  refine ⟨((a,b), zeroJet J), s, ?_⟩
  rw [columns_eq, hs, map_one]
  change (1 : MvPolynomial (Fin 4) ℤ).coeff 0 ≠ 0
  rw [← constantCoeff_eq, map_one]
  exact one_ne_zero

theorem TargetEstimates.interpolation_bound [Nonempty A] [Nonempty B]
    (h : g.TargetEstimates M N e L k u J C D a t) :
    0 < g.interpolationMax J ∧ g.interpolationMax J ^ a ≤ t^(3*(J+1)) := by
  have hne := g.interpolation_nonzero J
  obtain ⟨i,p,he⟩ := entryMax_eq hne
  refine ⟨entryMax_pos hne, ?_⟩
  rw [interpolationMax, he]
  exact h.small i p

theorem HelperEstimates.matrix_bounds [Fintype (Probe M N e L u C D)]
    (h : g.HelperEstimates M N e L k u J C D H) :
    let F := fun i : (A × B) × Jet J => g.firstEntry M N e L u C D i
    let G := fun i : (A × B) × Jet J => g.secondEntry M N e L k u C D i
    g.interpolationMax J ≤ H^(3*(J+1)) ∧
    entryMax F ≤ H^(D*(L*u)) ∧ entryMax G ≤ H^((D+C+2)*(L*u)) :=
  ⟨entryMax_le h.small, entryMax_le h.first, entryMax_le h.second⟩

end Grid

end Singmaster.Products
