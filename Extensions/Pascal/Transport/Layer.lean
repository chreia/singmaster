module

public import Pascal.Transport.Errors
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integral numerators with a common denominator

A layer records the numerators in both directions. Their two products
are the square of the denominator times the identity.
-/

@[expose] public section

namespace Singmaster.Transport

open Matrix Finset

structure Layer (α β : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (d : ℕ) where
  num : Matrix β α ℤ
  back : Matrix α β ℤ
  positive : 0 < d
  left : back * num = ((d : ℤ)^2) • (1 : Matrix α α ℤ)
  right : num * back = ((d : ℤ)^2) • (1 : Matrix β β ℤ)

namespace Layer

variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι] {d e : ℕ}

def reverse (R : Layer α β d) : Layer β α d :=
  ⟨R.back,R.num,R.positive,R.right,R.left⟩

@[simp] theorem reverse_reverse (R : Layer α β d) : R.reverse.reverse = R := rfl

omit [Fintype α] [DecidableEq γ] in
theorem compose_inverse
    (R : Matrix β α ℤ) (S : Matrix γ β ℤ)
    (R' : Matrix α β ℤ) (S' : Matrix β γ ℤ)
    (hR : R'*R = ((d : ℤ)^2) • (1 : Matrix α α ℤ))
    (hS : S'*S = ((e : ℤ)^2) • (1 : Matrix β β ℤ)) :
    R' * S' * (S * R) = (((d*e : ℕ) : ℤ)^2) • (1 : Matrix α α ℤ) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc S', hS, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, hR, smul_smul, Nat.cast_mul, mul_pow, mul_comm ((e : ℤ)^2)]

def follow (R : Layer α β d) (S : Layer β γ e) : Layer α γ (d*e) where
  num := S.num * R.num
  back := R.back * S.back
  positive := Nat.mul_pos R.positive S.positive
  left := compose_inverse _ _ _ _ R.left S.left
  right := by
    rw [Nat.mul_comm d e]
    exact compose_inverse _ _ _ _ S.right R.right

def shuffle (σ : α ≃ β) : Matrix β α ℤ :=
  Matrix.of fun y x => if σ x = y then 1 else 0

omit [Fintype α] [Fintype β] [DecidableEq α] in
@[simp] theorem shuffle_apply (σ : α ≃ β) (y : β) (x : α) :
    shuffle σ y x = if σ x = y then 1 else 0 := rfl

omit [Fintype α] [Fintype γ] [DecidableEq α] in
theorem shuffle_mul (σ : α ≃ β) (τ : β ≃ γ) :
    shuffle τ * shuffle σ = shuffle (σ.trans τ) := by
  ext i j
  simp [Matrix.mul_apply]
  rfl

omit [Fintype α] in
theorem shuffle_inverse (σ : α ≃ β) : shuffle σ.symm * shuffle σ = 1 := by
  rw [shuffle_mul]
  ext i j
  simp [Matrix.one_apply, eq_comm]

def perm (σ : α ≃ β) : Layer α β 1 where
  num := shuffle σ
  back := shuffle σ.symm
  positive := Nat.zero_lt_one
  left := by simpa using shuffle_inverse σ
  right := by simpa using shuffle_inverse σ.symm

def identity (α : Type*) [Fintype α] [DecidableEq α] : Layer α α 1 :=
  perm (Equiv.refl α)

@[simp] theorem identity_num : (identity α).num = 1 := by
  ext i j
  simp [identity, perm, Matrix.one_apply, eq_comm]

@[simp] theorem identity_back : (identity α).back = 1 := identity_num

omit [Fintype α] [DecidableEq β] in
theorem blocks_inverse (R : ι → Matrix β α ℤ) (R' : ι → Matrix α β ℤ)
    (h : ∀ i, R' i * R i = ((d : ℤ)^2) • (1 : Matrix α α ℤ)) :
    blockDiagonal R' * blockDiagonal R = ((d : ℤ)^2) • (1 : Matrix (α × ι) (α × ι) ℤ) := by
  rw [← blockDiagonal_mul]
  simp only [h]
  exact (blockDiagonal_smul _ (1 : ι → Matrix α α ℤ)).trans
    (by rw [blockDiagonal_one])

def blocks (hd : 0 < d) (R : ι → Layer α β d) : Layer (α × ι) (β × ι) d where
  num := blockDiagonal fun i => (R i).num
  back := blockDiagonal fun i => (R i).back
  positive := hd
  left := blocks_inverse _ _ (fun i => (R i).left)
  right := blocks_inverse _ _ (fun i => (R i).right)

def repeated (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Layer α β d) :
    Layer (α × ι) (β × ι) d := blocks R.positive (fun _ => R)

end Layer
end Singmaster.Transport
