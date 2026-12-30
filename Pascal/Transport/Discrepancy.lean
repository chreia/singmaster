module

public import Pascal.Transport.Layer
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi

/-!
# Discrepancy of an integral numerator over a field

The channel sections can be arbitrary linear maps. The packet hypotheses
are needed only to bound the discrepancies of the elementary line blocks.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Matrix Finset LinearMap Module

variable {α β γ : Type*} [Fintype α] [Fintype β] {K : Type*} [Field K]
  {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- The matrix acts on the index coordinate of vector-valued data. -/
def action (K U : Type*) [Field K] [AddCommGroup U] [Module K U] (R : Matrix β α ℤ) :
    (α → U) →ₗ[K] (β → U) where
  toFun x j := ∑ i, (R j i : K) • x i
  map_add' x y := by ext j; simp [smul_add, sum_add_distrib]
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)

def sections (F : Mask → U →ₗ[K] V) (A : α → Mask) : (α → U) →ₗ[K] (α → V) where
  toFun x i := F (A i) (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

def discrepancy (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask)
    (R : Matrix β α ℤ) : (α → U) →ₗ[K] (β → V) :=
  (action K V R).comp (sections F A) - (sections F B).comp (action K U R)

def error (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask)
    (R : Matrix β α ℤ) : ℕ :=
  Module.finrank K (LinearMap.range (discrepancy F A B R))

omit [Fintype β] in
theorem discrepancy_apply (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask)
    (R : Matrix β α ℤ) (x : α → U) (j : β) :
    discrepancy F A B R x j =
      ∑ i, (R j i : K) • (F (A i) (x i) - F (B j) (x i)) := by
  simp only [discrepancy, LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply,
    action, sections, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    smul_sub, sum_sub_distrib]

theorem action_mul (K U : Type*) [Field K] [AddCommGroup U] [Module K U]
    (R : Matrix β α ℤ) (S : Matrix γ β ℤ) :
    action K U (S*R) = (action K U S).comp (action K U R) := by
  ext x i
  simp only [action, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Int.cast_sum, Int.cast_mul, Finset.sum_smul, Finset.smul_sum, mul_smul,
    LinearMap.comp_apply]
  rw [sum_comm]

theorem discrepancy_mul (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask)
    (C : γ → Mask) (R : Matrix β α ℤ) (S : Matrix γ β ℤ) :
    discrepancy F A C (S*R) =
      (action K V S).comp (discrepancy F A B R) +
      (discrepancy F B C S).comp (action K U R) := by
  simp only [discrepancy, action_mul, LinearMap.comp_sub, LinearMap.sub_comp,
    LinearMap.comp_assoc, sub_add_sub_cancel]

end Singmaster.Transport
