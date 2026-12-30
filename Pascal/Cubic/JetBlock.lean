module

public import Pascal.Cubic.Taylor

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Finset
open scoped Matrix.Norms.Operator

def split : Fin 4 ⊕ Fin 4 ≃ Idx := finSumFinEquiv

@[simp] theorem split_fst (i : Fin 4) : (split (.inl i)).val = i.val := rfl
@[simp] theorem split_snd (i : Fin 4) : (split (.inr i)).val = 4+i.val := rfl

def entry (i : Idx) : Mat →ₗ[ℝ] ℝ where
  toFun A := 4096^i.val * A i 0
  map_add' A B := by simp [mul_add]
  map_smul' c A := by simp [mul_left_comm]

@[simp] theorem entry_shift (i : Idx) (m : ℕ) :
    entry i (shift m) = if i.val = m then 1 else 0 := shift_entry _ _

theorem cols_left (A : Mat) (j : Fin 4) :
    cols (shift 1) A (split (.inl j)) = shift j.val := by
  fin_cases j <;> simp [split, cols] <;> rfl

set_option maxHeartbeats 800000 in
theorem cols_right {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (i j : Fin 4) :
    entry (split (.inr i)) (cols (shift 1) (mainTerm r (shift 1)) (split (.inr j))) =
    minor r i j := by
  fin_cases j
  · change entry (split (.inr i)) (mainTerm r (shift 1)) = _
    rw [taylor hr hr']
    fin_cases i <;> norm_num [minor]
  · change entry (split (.inr i)) (shift 1 * mainTerm r (shift 1)) = _
    rw [taylor hr hr']
    simp only [mul_add, mul_smul_comm, shift_mul]
    fin_cases i <;> norm_num [minor]
  · change entry (split (.inr i)) (mainTerm r (shift 1)^2) = _
    rw [taylor_sq hr hr']
    fin_cases i <;> norm_num [minor]
  · change entry (split (.inr i)) (shift 1 * mainTerm r (shift 1)^2) = _
    rw [taylor_sq hr hr']
    simp only [mul_add, mul_smul_comm, shift_mul]
    fin_cases i <;> norm_num [minor]


end Singmaster.Cubic

