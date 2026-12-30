module

public import Pascal.Cubic.JetBlock

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Finset
open scoped Matrix.Norms.Operator

theorem corner_det (B : Mat) (D : Matrix (Fin 4) (Fin 4) ℝ)
    (h₁ : ∀ (i : Idx) (j : Fin 4), B i (split (.inl j)) = if i.val = j.val then 1 else 0)
    (h₂ : ∀ (i j : Fin 4), B (split (.inr i)) (split (.inr j)) = D i j) :
    B.det = D.det := by
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    .of fun i j => B (split (.inl i)) (split (.inr j))
  have he : reindex split.symm split.symm B = fromBlocks 1 U 0 D := by
    ext (i|i) (j|j)
    · change B (split (.inl i)) (split (.inl j)) = _
      rw [h₁, fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases h : i.val = j.val <;> simp [Fin.ext_iff, h]
    · rfl
    · change B (split (.inr i)) (split (.inl j)) = _
      rw [h₁, fromBlocks_apply₂₁, Matrix.zero_apply, ite_eq_right]
      change 4 + i.val ≠ j.val
      omega
    · exact h₂ i j
  rw [← det_reindex_self split.symm B, he, det_fromBlocks_zero₂₁, det_one, one_mul]

theorem scaled_jets (X A : Mat) :
    4096^28 * (jets X A).det = (Matrix.of fun i j => entry i (cols X A j)).det := by
  have hb := det_mul_column (fun i : Idx => (4096:ℝ)^i.val) (jets X A)
  rw [prod_pow_eq_pow_sum, show (∑ j : Idx, j.val) = 28 by simp [Idx, Fin.sum_univ_succ]] at hb
  exact hb.symm

theorem jets_det {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    4096^28 * (jets (shift 1) (mainTerm r (shift 1))).det = (minor r).det := by
  rw [scaled_jets]
  apply corner_det
  · intro i j
    rw [of_apply, cols_left, entry_shift]
  · exact cols_right hr hr'

end Singmaster.Cubic


