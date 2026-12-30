module

public import Pascal.Transport.Box
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# Mismatches between two finite lists of masks

Repeated symbols are kept as separate indices. Every estimate uses the
number of exceptional indices before normalizing by the list length.
-/

@[expose] public section

namespace Singmaster.Transport

open Finset

variable {α β γ : Type*}

/-- A permutation of the second coordinate chosen using the first. -/
def fiberPerm (σ : α → Equiv.Perm β) : Equiv.Perm (α × β) where
  toFun x := (x.1, σ x.1 x.2)
  invFun x := (x.1, (σ x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem fiberPerm_apply (σ : α → Equiv.Perm β) (a : α) (b : β) :
    fiberPerm σ (a,b) = (a, σ a b) := rfl

@[simp] theorem fiberPerm_symm (σ : α → Equiv.Perm β) :
    (fiberPerm σ).symm = fiberPerm (fun a => (σ a).symm) := rfl

variable [Fintype α]

def mismatch (σ : α ≃ β) (f : α → Mask) (g : β → Mask) : ℕ :=
  (univ.filter (fun x => f x ≠ g (σ x))).card

theorem mismatch_sum (σ : α ≃ β) (f : α → Mask) (g : β → Mask) :
    mismatch σ f g = ∑ x, if f x ≠ g (σ x) then 1 else 0 :=
  card_filter _ _

theorem mismatch_le (σ : α ≃ β) (f : α → Mask) (g : β → Mask) :
    mismatch σ f g ≤ Fintype.card α := card_le_univ _

theorem mismatch_symm [Fintype β] (σ : α ≃ β) (f : α → Mask) (g : β → Mask) :
    mismatch σ.symm g f = mismatch σ f g := by
  rw [mismatch_sum, mismatch_sum, ← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl (fun i _ => by simp [ne_comm])

theorem mismatch_triangle [Fintype β] (σ : α ≃ β) (τ : β ≃ γ) (f : α → Mask) (g : β → Mask)
    (h : γ → Mask) :
    mismatch (σ.trans τ) f h ≤ mismatch σ f g + mismatch τ g h := by
  rw [mismatch_sum, mismatch_sum, mismatch_sum, ← Equiv.sum_comp σ
    (fun y => if g y ≠ h (τ y) then (1 : ℕ) else 0), ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Equiv.trans_apply]
  split_ifs <;> first | omega | grind

theorem mismatch_mul_left (σ : α ≃ β) (f : α → Mask) (g : β → Mask) (h : Mask) :
    mismatch σ (fun a => h*f a) (fun b => h*g b) = mismatch σ f g := by
  simp [mismatch]

theorem mismatch_mul_right (σ : α ≃ β) (f : α → Mask) (g : β → Mask) (h : Mask) :
    mismatch σ (fun a => f a*h) (fun b => g b*h) = mismatch σ f g := by
  simp [mismatch]

variable [Fintype β]

theorem mismatch_fiberPerm (σ : α → Equiv.Perm β) (f g : α × β → Mask) :
    mismatch (fiberPerm σ) f g =
      ∑ a, mismatch (σ a) (fun b => f (a,b)) (fun b => g (a,b)) := by
  simp only [mismatch_sum, Fintype.sum_prod_type, fiberPerm_apply]
  rfl

theorem mismatch_fiberPerm_le (σ : α → Equiv.Perm β) (f g : α × β → Mask)
    {d : ℕ} (h : ∀ a, mismatch (σ a) (fun b => f (a,b)) (fun b => g (a,b)) ≤ d) :
    mismatch (fiberPerm σ) f g ≤ Fintype.card α * d := by
  rw [mismatch_fiberPerm]
  exact (sum_le_sum (fun a _ => h a)).trans (by simp)

end Singmaster.Transport
