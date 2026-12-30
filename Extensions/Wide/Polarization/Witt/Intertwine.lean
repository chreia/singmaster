module

public import Wide.Polarization.Witt.Transpose

/-!
# The translated extension and its module action
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ : Type} {p N q : ℕ} [Fact p.Prime] [Fintype ι] [Fintype σ]

namespace Retracts

variable {A : σ → ι → ℤ} {W : ι → MvPolynomial σ (ZMod p)}
    {P : Scalar σ (ZMod p) →ₗ[ZMod p] Scalar ι (ZMod p)}
    {F : Scalar ι (ZMod p)}

theorem monomial_action (h : Retracts A W N q P) (hw : Triangular A W)
    {E : Scalar σ (ZMod p)} {e : ℕ} (he : E.IsWeightedHomogeneous (weight p) e)
    (d : ι × Bool →₀ ℕ) (hd : Finsupp.weight (weight p) d + e ≤ N) :
    P (push A W (monomial d 1) * E) = monomial d 1 * P E := by
  induction d using index_induction with
  | zero => rw [← one_def, map_one, one_mul, one_mul]
  | step d j ih =>
    rw [map_add, Finsupp.weight_single, one_smul] at hd
    have hu := hw.graded (isWeightedHomogeneous_monomial _ d (1 : ZMod p) rfl)
    rw [monomial_inc, map_mul (push A W), push_X, mul_comm _ (symbol _ _ _), mul_assoc,
      h.step _ (hu.mul he) (by omega), ih (by omega), mul_comm _ (X j), mul_assoc]

theorem score_action (h : Retracts A W N q P) (hw : Triangular A W)
    (hN : N < p*p) (hf : F.weightedTotalDegree (weight p) ≤ N)
    {E : Scalar σ (ZMod p)} {e : ℕ} (he : E.IsWeightedHomogeneous (weight p) e)
    (d : ι × Bool →₀ ℕ) :
    score p (push A W (monomial d 1) * E) (adjoint hN P F) =
      score p (monomial d 1 * P E) F := by
  have hm := isWeightedHomogeneous_monomial (weight p) d (1 : ZMod p) rfl
  have hu := (hw.graded hm).mul he
  by_cases hb : Finsupp.weight (weight p) d + e ≤ N
  · have hband : push A W (monomial d 1) * E ∈ band σ p N :=
      mem_band.mpr ((mem_band.mp (homog_band hu)).trans hb)
    rw [adjoint_score _ _ _ hband, h.monomial_action hw he d hb]
  · have hh := Nat.lt_of_not_ge hb
    rw [score_high hu ((adjoint_bound hN P F).trans_lt hh),
      score_high (hm.mul (h.graded he)) (hf.trans_lt hh)]

theorem op_restrict (h : Retracts A W N q P) (hw : Triangular A W)
    (hN : N < p*p) (hf : F.weightedTotalDegree (weight p) ≤ N)
    {E : Scalar σ (ZMod p)} {e : ℕ} (he : E.IsWeightedHomogeneous (weight p) e) :
    restrictAt (code A p) (op p E (adjoint hN P F)) = op p (P E) F := by
  refine detect_eq hN ((restrict_total A _).trans
    ((op_total _ _).trans (adjoint_bound _ _ _))) ((op_total _ _).trans hf) ?_
  intro d _
  rw [hw.pair_restrict, ← score_mul, ← score_mul, h.score_action hw hN hf he]

theorem translated (h : Retracts A W N q P) (hw : Triangular A W)
    (hN : N < p*p) (hf : F.weightedTotalDegree (weight p) ≤ N)
    (x : ι → Graph.W p (ZMod p)) :
    shift p (signed A x) (adjoint hN P F) = adjoint hN P (shift p x F) := by
  refine detect_eq hN ((shift_total _ _).trans (adjoint_bound _ _ _))
    (adjoint_bound _ _ _) ?_
  intro e he
  rw [adjoint_score _ _ _ (mono_band he), score_apply, score_apply, op_shift, op_shift,
    ← constantCoeff_shift_restrict, h.op_restrict hw hN hf
      (isWeightedHomogeneous_monomial _ e (1 : ZMod p) rfl)]

theorem polarizes (h : Retracts A W N q P) (hw : Triangular A W)
    (hN : N < p*p) : Polarizes A N q p (adjoint hN P) where
  one := h.adjoint_one hN
  graded _ := h.adjoint_graded hN
  channel _ _ he b := h.adjoint_cap hN _ he b
  translate hf := h.translated hw hN hf

end Retracts

end Singmaster.Polarization.Witt

