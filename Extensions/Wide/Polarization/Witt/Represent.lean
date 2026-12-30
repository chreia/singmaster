module

public import Wide.Polarization.Witt.Detect

/-!
# Transport of differential generators through the signed substitution
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ : Type} {p N : ℕ} [Fact p.Prime]

theorem score_component {D : Scalar ι (ZMod p)}
    (hd : D.IsWeightedHomogeneous (weight p) N) (F : Scalar ι (ZMod p)) :
    score p D F = score p D (weightedHomogeneousComponent (weight p) N F) := by
  rw [← sub_eq_zero, ← map_sub]
  by_contra hn
  obtain ⟨d,hd',e,he,hh⟩ := score_same (balanced_weight p) hn
  rw [mem_support_iff] at he
  apply he
  simp [coeff_weightedHomogeneousComponent, hh.symm.trans (hd (mem_support_iff.mp hd'))]

variable [Fintype ι] (A : σ → ι → ℤ)

def pull (p : ℕ) [Fact p.Prime] :
    Scalar σ (ZMod p) →ₗ[ZMod p] Scalar ι (ZMod p) where
  toFun := restrictAt (code A p)
  map_add' := map_add _
  map_smul' := by intros; simp [smul_eq_C_mul]

theorem pull_apply (F : Scalar σ (ZMod p)) : pull A p F = restrictAt (code A p) F := rfl

theorem pull_component (F : Scalar σ (ZMod p)) {d : ι × Bool →₀ ℕ}
    (hd : Finsupp.weight (weight p) d = N) :
    (pull A p F).coeff d =
      (pull A p (weightedHomogeneousComponent (weight p) N F)).coeff d := by
  by_contra hn
  have hz : d ∈ (pull A p (F - weightedHomogeneousComponent (weight p) N F)).support := by
    rw [mem_support_iff, map_sub]
    simpa using sub_ne_zero.mpr hn
  obtain ⟨e,he,he'⟩ := source_monomial _ hz
  have h := restrict_graded A (isWeightedHomogeneous_monomial (weight p) e (1 : ZMod p) rfl)
    (mem_support_iff.mp he')
  rw [mem_support_iff] at he
  exact he (by simp [coeff_weightedHomogeneousComponent, h.symm.trans hd])

/-- A channel differential polynomial representing one input generator. -/
structure Represents (p : ℕ) [Fact p.Prime] (j : ι × Bool) (V : Scalar σ (ZMod p)) : Prop where
  homog : V.IsWeightedHomogeneous (weight p) (weight p j)
  eval (F : Scalar σ (ZMod p)) :
    score p V F = (restrictAt (code A p) F).coeff (testIndex p j)

theorem exists_representation [Finite σ] (p : ℕ) [Fact p.Prime] (j : ι × Bool) :
    ∃ V, Represents A p j V := by
  have hp := (Fact.out : p.Prime)
  have hN : weight p j < p*p := by
    have hp' : p < p*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    have hp'' := hp.one_lt
    unfold weight
    split <;> omega
  let b := band σ p (weight p j)
  let Φ := ((lcoeff (ZMod p) (testIndex p j)).comp (pull A p)).comp b.subtype
  obtain ⟨D,hD⟩ := (pairing_dual (ι := σ) hN).2 Φ
  let V := weightedHomogeneousComponent (weight p) (weight p j) D.val
  have hV : V.IsWeightedHomogeneous (weight p) (weight p j) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  refine ⟨V,hV,fun F => ?_⟩
  rw [score_component hV, ← pull_apply,
    pull_component A F (test_weight (balanced_weight p) j)]
  let G := weightedHomogeneousComponent (weight p) (weight p j) F
  have hG : G.IsWeightedHomogeneous (weight p) (weight p j) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  change score p (weightedHomogeneousComponent _ _ D.val) G = _
  rw [component_distribution hG]
  exact DFunLike.congr_fun hD (⟨G,homog_band hG⟩ : b)

variable {A}

theorem Represents.action {j : ι × Bool} {V : Scalar σ (ZMod p)}
    (h : Represents A p j V) (F : Scalar σ (ZMod p)) :
    op p V F = along (code A p) (testIndex p j) F := by
  ext d
  rw [coeff_op, h.eval, ← constantCoeff_along, diff, along_comm]
  exact constantCoeff_diff _ _

theorem Represents.restrict {j : ι × Bool} {V : Scalar σ (ZMod p)}
    (h : Represents A p j V) (F : Scalar σ (ZMod p)) :
    op p (X j) (restrictAt (code A p) F) =
      restrictAt (code A p) (op p V F) := by
  rw [h.action, op_X, gen, diff_restrict]

end Singmaster.Polarization.Witt

