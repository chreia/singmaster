module

public import Pascal.Packet.Padding

/-!
# Tensor products of integral transport layers

Tensoring over the channels preserves the row bounds and congruences.
The denominator of the tensor layer is the product of the denominators.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Matrix

variable {α β σ : Type*} [Fintype σ] {q : ℕ}

/-- A channel product written directly as a matrix of integers. -/
def tensorNum (R : σ → Matrix β α ℤ) : Matrix (σ → β) (σ → α) ℤ :=
  Matrix.of fun y x => ∏ i, R i (y i) (x i)

theorem tensor_matches {R S : σ → Matrix β α ℤ} (h : ∀ i, Matches q (R i) (S i)) :
    Matches q (tensorNum R) (tensorNum S) :=
  fun y x => Int.ModEq.prod (fun i _ => h i (y i) (x i))

variable [Fintype α] [DecidableEq σ]

theorem tensor_rows {R : σ → Matrix β α ℤ} {H : σ → ℕ}
    (h : ∀ i, RowBound (R i) (H i)) : RowBound (tensorNum R) (∏ i, H i) := by
  intro y
  simp only [tensorNum, Matrix.of_apply, Int.natAbs_prod]
  rw [← Fintype.prod_sum (κ := fun _ : σ => α) (fun i x => (R i (y i) x).natAbs)]
  exact Finset.prod_le_prod (fun i _ => h i (y i))

variable [Fintype β] [DecidableEq α] {d H : σ → ℕ}

omit [Fintype α] in
theorem tensor_inverse (R : σ → Matrix β α ℤ) (S : σ → Matrix α β ℤ)
    (h : ∀ i, S i * R i = ((d i : ℤ)^2) • (1 : Matrix α α ℤ)) :
    tensorNum S * tensorNum R =
      (((∏ i, d i) : ℤ)^2) • (1 : Matrix (σ → α) (σ → α) ℤ) := by
  ext x y
  have he (i : σ) :
      ∑ t, S i (x i) t * R i t (y i) =
        ((d i : ℤ)^2) * if x i = y i then 1 else 0 := by
    rw [← Matrix.mul_apply, h, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [Matrix.mul_apply]
  simp only [tensorNum, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : σ => β) (fun i t => S i (x i) t * R i t (y i))]
  simp only [he, Finset.prod_mul_distrib, Fintype.prod_ite_zero, Finset.prod_const_one,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, funext_iff, ← Finset.prod_pow]

variable [DecidableEq β]

/-- Transport across the whole channel array. -/
def tensorLayer (R : ∀ i, Layer α β (d i)) :
    Layer (σ → α) (σ → β) (∏ i, d i) where
  num := tensorNum fun i => (R i).num
  back := tensorNum fun i => (R i).back
  positive := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (R i).positive.ne')
  left := by
    rw [Nat.cast_prod]
    exact tensor_inverse _ _ fun i => (R i).left
  right := by
    rw [Nat.cast_prod]
    exact tensor_inverse _ _ fun i => (R i).right

theorem tensor_height {R : ∀ i, Layer α β (d i)} (h : ∀ i, (R i).Height (H i)) :
    (tensorLayer R).Height (∏ i, H i) :=
  ⟨Finset.prod_le_prod (fun i _ => (h i).1), tensor_rows (fun i => (h i).2.1),
    tensor_rows (fun i => (h i).2.2)⟩

theorem tensor_height_const {d H : ℕ} {R : σ → Layer α β d}
    (h : ∀ i, (R i).Height H) :
    (tensorLayer (d := fun _ => d) R).Height (H ^ Fintype.card σ) := by
  simpa only [Finset.prod_const, Finset.card_univ] using
    (tensor_height (d := fun _ => d) (H := fun _ => H) (R := R) h)

theorem tensor_num {R : ∀ i, Layer α β (d i)} (y : σ → β) (x : σ → α) :
    (tensorLayer R).num y x = ∏ i, (R i).num (y i) (x i) := rfl

end Singmaster.Packet

