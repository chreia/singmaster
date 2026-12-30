module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Clearing a span relation by a single determinant

Use as many given columns as possible in a square matrix of nonzero
determinant. The columns left over have zero Cramer coordinates at every
target admitting a nonzero multiple in the given span.
-/

@[expose] public section

namespace Singmaster.Contact.Elimination

open Matrix Finset

variable {Q R I : Type*} [Fintype Q] [DecidableEq Q] [CommRing R] [IsDomain R]
  {small : R → Prop} {S : Finset I} {v : I → Q → R} {b : Q → R} {c : I → R} {u : R}

theorem clear_columns (h0 : small 0) (h1 : small 1)
    (hv : ∀ i ∈ S, ∀ r, small (v i r)) (hu : u ≠ 0)
    (hb : u • b = ∑ i ∈ S, c i • v i) :
    ∃ M : Matrix Q Q R, M.det ≠ 0 ∧ (∀ r j, small (M r j)) ∧
      ∀ j, M.cramer b j ≠ 0 → ∃ i ∈ S, ∀ r, M r j = v i r := by
  classical
  let good (T : Finset Q) := ∃ M : Matrix Q Q R, M.det ≠ 0 ∧ (∀ r j, small (M r j)) ∧
      ∀ j ∈ T, ∃ i ∈ S, ∀ r, M r j = v i r
  let G := (univ : Finset (Finset Q)).filter good
  have hG : G.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,1,by rw [det_one]; exact one_ne_zero,?_,?_⟩⟩
    · intro r j
      rw [Matrix.one_apply]
      split <;> assumption
    simp
  obtain ⟨T,hT,hmax⟩ := G.exists_max_image Finset.card hG
  obtain ⟨M,hd,hs,ht⟩ := (mem_filter.mp hT).2
  refine ⟨M,hd,hs,fun j hj => ht j ?_⟩
  by_contra hj'
  have hz (i) (hi : i ∈ S) : M.cramer (v i) j = 0 := by
    rw [Matrix.cramer_apply]
    by_contra hn
    have hnew : insert j T ∈ G := by
      refine mem_filter.mpr ⟨mem_univ _,M.updateCol j (v i),hn,?_,?_⟩
      · intro r s
        rw [Matrix.updateCol_apply]
        split
        · exact hv i hi r
        exact hs r s
      intro s h
      by_cases he : s = j
      · subst s
        exact ⟨i,hi, fun _ => Matrix.updateCol_self⟩
      obtain ⟨a,ha,hcol⟩ := ht s ((mem_insert.mp h).resolve_left he)
      exact ⟨a,ha,fun r => (Matrix.updateCol_ne he).trans (hcol r)⟩
    exact (Nat.not_succ_le_self T.card)
      ((card_insert_of_notMem hj').symm.le.trans (hmax _ hnew))
  apply mul_ne_zero hu hj
  change (u • M.cramer b) j = 0
  rw [← map_smul, hb, map_sum, Finset.sum_apply]
  exact sum_eq_zero fun i hi => by rw [map_smul,Pi.smul_apply,hz i hi,smul_zero]

end Singmaster.Contact.Elimination
