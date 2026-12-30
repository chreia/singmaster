module

public import Pascal.Transport.Walk

/-!
# Attaching a permutation at the end of a transport
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι]
  {d e q m J ν H E : ℕ}

def Layer.finish (R : Layer α β d) (σ : β ≃ γ) : Layer α γ d :=
  (R.follow (Layer.perm σ)).castDen (Nat.mul_one d)

theorem Layer.Compatible.finish {R : Layer α β d} {S : Layer α β e}
    (h : Compatible q R S) (σ : β ≃ γ) :
    Compatible q (R.finish σ) (S.finish σ) :=
  (h.follow (.refl q (perm σ))).castDen _ _

theorem Layer.Compatible.finish_identity {R : Layer α α d}
    (h : Compatible q (identity α) R) (σ : α ≃ β) :
    Compatible q (perm σ) (R.finish σ) := by
  have hh := h.finish σ
  unfold Compatible at hh ⊢
  simp only [Layer.finish, Layer.castDen, Layer.follow, identity_num, identity_back,
    Matrix.one_mul, Matrix.mul_one] at hh
  exact hh

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [Module.Finite K U] {F : Mask → U →ₗ[K] V} {A : α → Mask} {B : β → Mask}

theorem Cost.finish {R : Layer α β d} (h : Cost F A B R H E)
    (σ : β ≃ γ) (C : γ → Mask) :
    Cost F A C (R.finish σ) H (E + mismatch σ B C * finrank K U) := by
  have h' := (h.follow (Cost.perm F B C σ)).castDen (Nat.mul_one d)
  rw [Nat.mul_one H] at h'
  exact h'

omit [DecidableEq α] [DecidableEq β] [Fintype β] [DecidableEq ι] in
theorem mismatch_repeated_left (σ : α ≃ β) (A : α → Mask) (B : β → Mask)
    (h : ι → Mask) :
    mismatch (Equiv.prodCongr (Equiv.refl ι) σ)
      (fun i => h i.1 * A i.2) (fun i => h i.1 * B i.2) =
    Fintype.card ι * mismatch σ A B := by
  rw [mismatch_sum, Fintype.sum_prod_type]
  calc
    _ = ∑ _ : ι, mismatch σ A B := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mismatch_mul_left σ A B (h i), mismatch_sum]
      rfl
    _ = _ := by simp

/-- Index order for an outer buffer with one independent copy at each symbol. -/
def buffered (J ν m : ℕ) (A : α → Mask) (i : Alphabet J ν m × α) : Mask :=
  i.1.2.val * A i.2

end Singmaster.Transport
