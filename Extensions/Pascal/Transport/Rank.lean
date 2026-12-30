module

public import Pascal.Transport.Discrepancy
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Rank estimates for composition, permutations, and sums of blocks
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Matrix Finset Module

variable {α β γ ι : Type*} {K : Type*} [Field K]
  {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

section Composition

variable [Fintype α] [Fintype β] [Module.Finite K U]

theorem error_mul (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask)
    (C : γ → Mask) (R : Matrix β α ℤ) (S : Matrix γ β ℤ) :
    error F A C (S*R) ≤ error F A B R + error F B C S := by
  let D := discrepancy F A B R
  let E := discrepancy F B C S
  let T : D.range × E.range →ₗ[K] (γ → V) :=
    ((action K V S).comp D.range.subtype).coprod E.range.subtype
  have hs : (discrepancy F A C (S*R)).range ≤ T.range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨(D.rangeRestrict x, E.rangeRestrict (action K U R x)), ?_⟩
    rw [discrepancy_mul F A B C]
    rfl
  exact (Submodule.finrank_mono hs).trans (T.finrank_range_le.trans_eq finrank_prod)

end Composition

section Permutations

variable [Fintype α] [DecidableEq β]

theorem discrepancy_shuffle (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask)
    (σ : α ≃ β) (x : α → U) (i : α) :
    discrepancy F A B (Layer.shuffle σ) x (σ i) =
      F (A i) (x i) - F (B (σ i)) (x i) := by
  rw [discrepancy_apply, sum_eq_single i]
  · simp
  · intro j _ hne
    simp [hne]
  · simp

def fill (K U : Type*) [Field K] [AddCommGroup U] [Module K U]
    [DecidableEq α] (D : Finset α) : (↥D → U) →ₗ[K] (α → U) where
  toFun x i := if hi : i ∈ D then x ⟨i,hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ D <;> simp [hi]
  map_smul' c x := by
    funext i
    by_cases hi : i ∈ D <;> simp [hi]

theorem error_shuffle [Module.Finite K U] (F : Mask → U →ₗ[K] V) (A : α → Mask)
    (B : β → Mask) (σ : α ≃ β) :
    error F A B (Layer.shuffle σ) ≤ mismatch σ A B * finrank K U := by
  classical
  let D := univ.filter (fun i => A i ≠ B (σ i))
  let E := discrepancy F A B (Layer.shuffle σ)
  let T := E.comp (fill K U D)
  have hs : E.range ≤ T.range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨fun i => x i.val, ?_⟩
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [show T = E.comp (fill K U D) from rfl, LinearMap.comp_apply]
    unfold E
    rw [discrepancy_shuffle, discrepancy_shuffle]
    by_cases hi : A i = B (σ i)
    · simp [hi]
    · have hD : i ∈ D := mem_filter.mpr ⟨mem_univ _, hi⟩
      simp [fill, hD]
  apply (Submodule.finrank_mono hs).trans
  apply T.finrank_range_le.trans
  rw [finrank_pi_fintype]
  simp [D, mismatch]

end Permutations

section DirectSum

variable [Fintype α] [Fintype ι] [DecidableEq ι]

theorem discrepancy_blocks (F : Mask → U →ₗ[K] V) (A : α × ι → Mask)
    (B : β × ι → Mask) (R : ι → Matrix β α ℤ) (x : α × ι → U) (j : β) (k : ι) :
    discrepancy F A B (blockDiagonal R) x (j,k) =
      discrepancy F (fun i => A (i,k)) (fun i => B (i,k)) (R k) (fun i => x (i,k)) j := by
  rw [discrepancy_apply, discrepancy_apply, Fintype.sum_prod_type_right, sum_eq_single k]
  · simp only [blockDiagonal_apply_eq]
  · intro l _ hl
    simp only [blockDiagonal_apply_ne _ _ _ (Ne.symm hl), Int.cast_zero, zero_smul, sum_const_zero]
  · simp

theorem error_blocks [Module.Finite K U] (F : Mask → U →ₗ[K] V) (A : α × ι → Mask)
    (B : β × ι → Mask) (R : ι → Matrix β α ℤ) :
    error F A B (blockDiagonal R) ≤
      ∑ k, error F (fun i => A (i,k)) (fun i => B (i,k)) (R k) := by
  let D (k : ι) := discrepancy F (fun i => A (i,k)) (fun i => B (i,k)) (R k)
  let T : (∀ k, (D k).range) →ₗ[K] (β × ι → V) :=
    { toFun := fun x i => (x i.2).val i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : (discrepancy F A B (blockDiagonal R)).range ≤ T.range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨fun k => (D k).rangeRestrict (fun i => x (i,k)), ?_⟩
    ext ⟨j,k⟩
    rw [discrepancy_blocks]
    rfl
  exact (Submodule.finrank_mono hs).trans (T.finrank_range_le.trans_eq (finrank_pi_fintype K))

theorem error_blocks_le [Module.Finite K U] (F : Mask → U →ₗ[K] V) (A : α × ι → Mask)
    (B : β × ι → Mask) (R : ι → Matrix β α ℤ) {E : ℕ}
    (h : ∀ k, error F (fun i => A (i,k)) (fun i => B (i,k)) (R k) ≤ E) :
    error F A B (blockDiagonal R) ≤ Fintype.card ι * E :=
  (error_blocks F A B R).trans ((sum_le_sum (fun k _ => h k)).trans (by simp))

end DirectSum

end Singmaster.Transport
