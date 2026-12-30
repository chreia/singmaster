module

public import Wide.Polarization.Witt.Nested
public import Wide.Polarization.Witt.Order

/-!
# Joint weight identities for ordinary and signed translations
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ K : Type} [CommRing K] {p : ℕ}

/-- The positive slot has p times the weight of the base in every channel. -/
def Balanced (p : ℕ) (w : ι × Bool → ℕ) : Prop :=
  ∀ i, w (i,true) = p * w (i,false)

theorem balanced_weight (p : ℕ) : Balanced p (weight (ι := ι) p) := by
  intro i
  simp [weight]

def axis (p : ℕ) [DecidableEq ι] (i : ι) (j : ι × Bool) : ℕ :=
  if i = j.1 then weight p j else 0

theorem balanced_axis (p : ℕ) [DecidableEq ι] (i : ι) : Balanced p (axis p i) := by
  intro j
  by_cases h : i = j <;> simp [weight, axis, h]

theorem axis_weight (p : ℕ) [DecidableEq ι] (i : ι) (e : ι × Bool →₀ ℕ) :
    Finsupp.weight (axis p i) e = sector p e i := by
  unfold sector
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ha, hb, Finsupp.add_apply, Finsupp.add_apply, mul_add, add_add_add_comm]
  | single j n =>
    obtain ⟨j,b⟩ := j
    rw [Finsupp.weight_single]
    by_cases h : i = j
    · subst j
      cases b <;> simp [axis, weight, mul_comm]
    · cases b <;> simp [axis, h]

variable [Fact p.Prime] [CharP K p]

theorem joint_series {w : ι × Bool → ℕ} {F : Scalar ι K} {n : ℕ}
    (hw : Balanced p w) (hF : F.IsWeightedHomogeneous w n) :
    Joint w w n (series (coordinate p) F) := by
  let g := nested K w w
  apply g.subst hF
  · intro r
    rw [series_C]
    exact joint_C w (isWeightedHomogeneous_C w r)
  · rintro ⟨i,b⟩
    have hx : g.vec (w (i,false)) (W.map (C (σ := ι × Bool)) (coordinate p i)) := by
      constructor
      · exact joint_C w (isWeightedHomogeneous_X K w _)
      · rw [← hw]
        exact joint_C w (isWeightedHomogeneous_X K w _)
    have hy : g.vec (w (i,false)) (W.map (MvPolynomial.map C) (coordinate p i)) := by
      constructor
      · rw [W.map_lo, coordinate_lo, map_X]
        exact joint_X _ _ _
      · rw [← hw, W.map_hi, coordinate_hi, map_X]
        exact joint_X _ _ _
    have hxy := g.vec_add hx hy
    rw [← series_coordinate] at hxy
    cases b
    · exact hxy.1
    · rw [hw]
      exact hxy.2

theorem diff_weight {w : ι × Bool → ℕ} {F : Scalar ι K} {n : ℕ}
    (hw : Balanced p w) (hF : F.IsWeightedHomogeneous w n) (d : ι × Bool →₀ ℕ)
    {e} (he : e ∈ (diff p d F).support) :
    Finsupp.weight w d + Finsupp.weight w e = n :=
  joint_series hw hF d e (mem_support_iff.mp he)

theorem diff_total (d : ι × Bool →₀ ℕ) (F : Scalar ι K) :
    (diff p d F).weightedTotalDegree (weight p) ≤ F.weightedTotalDegree (weight p) := by
  refine Finset.sup_le_iff.mpr ?_
  intro e he
  obtain ⟨e',he',he⟩ := source_monomial (diff p d) he
  have h := diff_weight (balanced_weight p)
    (isWeightedHomogeneous_monomial _ e' (1 : K) rfl) d he
  exact (Nat.le_add_left _ _).trans (h.le.trans (le_weightedTotalDegree _ he'))

theorem code_graded [Fintype ι] (A : σ → ι → ℤ) (j : σ) :
    (plain K (weight p)).vec 1 (code A p j) := by
  let g := plain K (weight (ι := ι) p)
  refine g.vec_sum _ _ ?_
  intro i
  refine g.vec_mul ?_ ?_
  · rw [← map_intCast (W.map (C (σ := ι × Bool) (R := K))) (A j i)]
    constructor
    · exact isWeightedHomogeneous_C _ _
    · rw [mul_zero]; exact isWeightedHomogeneous_C _ _
  · constructor
    · exact isWeightedHomogeneous_X _ (weight p) (i,false)
    · rw [mul_one]; exact isWeightedHomogeneous_X _ (weight p) (i,true)

theorem restrict_graded [Fintype ι] (A : σ → ι → ℤ) {F : Scalar σ K} {n : ℕ}
    (h : F.IsWeightedHomogeneous (weight p) n) :
    (restrictAt (code A p) F).IsWeightedHomogeneous (weight p) n := by
  apply (plain K _).subst h
  · intro r
    rw [restrictAt_C]
    exact isWeightedHomogeneous_C _ _
  · rintro ⟨i,b⟩
    have hz := code_graded (K := K) (p := p) A i
    rw [← restrictAt_coordinate (code A p) i] at hz
    cases b
    · exact hz.1
    · have hh := hz.2
      rw [mul_one] at hh
      exact hh

theorem restrict_total [Fintype ι] (A : σ → ι → ℤ) (F : Scalar σ K) :
    (restrictAt (code A p) F).weightedTotalDegree (weight p) ≤
      F.weightedTotalDegree (weight p) := by
  refine Finset.sup_le_iff.mpr ?_
  intro e he
  rw [mem_support_iff, F.as_sum, map_sum, coeff_sum] at he
  obtain ⟨d,hd,hd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact (restrict_graded A (isWeightedHomogeneous_monomial (weight p) d _ rfl) hd').le.trans
    (le_weightedTotalDegree _ hd)

theorem shifted_support (a : ι → W p K) {F : Scalar ι K} {e}
    (he : e ∈ (shift p a F).support) (w : ι × Bool → ℕ) (hw : Balanced p w) :
    ∃ d ∈ F.support, Finsupp.weight w e ≤ Finsupp.weight w d := by
  rw [mem_support_iff, ← constantCoeff_diff (p := p)] at he
  unfold diff at he
  rw [along_shift] at he
  have hn : diff p e F ≠ 0 := fun h => he (by rw [h, map_zero, map_zero])
  obtain ⟨c, hc⟩ := exists_coeff_ne_zero hn
  obtain ⟨d,hd,hm⟩ := source_monomial (diff p e) (mem_support_iff.mpr hc)
  have h := diff_weight hw (isWeightedHomogeneous_monomial _ d (1 : K) rfl) e hm
  exact ⟨d, hd, (Nat.le_add_right _ _).trans h.le⟩

theorem shift_total (a : ι → W p K) (F : Scalar ι K) :
    (shift p a F).weightedTotalDegree (weight p) ≤ F.weightedTotalDegree (weight p) := by
  refine Finset.sup_le_iff.mpr ?_
  intro e he
  obtain ⟨d,hd,hm⟩ := shifted_support a he _ (balanced_weight p)
  exact hm.trans (le_weightedTotalDegree _ hd)

theorem shift_sector (a : ι → W p K) {F : Scalar ι K} {e}
    (he : e ∈ (shift p a F).support) (i : ι) :
    ∃ d ∈ F.support, sector p e i ≤ sector p d i := by
  classical
  simpa only [axis_weight] using shifted_support a he _ (balanced_axis p i)

end Singmaster.Polarization.Witt

