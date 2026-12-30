module

public import Mathlib.Tactic.Linarith

/-!
# Integral slack in the repeated test

The arithmetic uses only integer inequalities. The block order is `J`, the
power at one block is `t`, and there are `N` blocks with at most `k` errors.
-/

@[expose] public section

namespace Singmaster.Majority

/-- Sufficient size conditions for the repeated test. -/
structure Budget (N k t J C D : ℕ) : Prop where
  blocks : 0 < N
  divisor_nine : 9 ≤ D
  short : 40 * (C + 25) * (J + 1) ≤ t
  few : max (20*C) (270*D) * k ≤ 157*N

/-- The ordinary cost of a normalized low block. -/
def lowCost (t J C D : ℕ) : ℕ := (D - 9) * t + (t/10 + 1) + 2 * (J + 1) * C

/-- The exponent common to the repeated upper representatives. -/
def exponent (N k t J D : ℕ) : ℕ := (N - k) * (D * t - 2 * J)

namespace Budget

variable {N k t J C D : ℕ} (b : Budget N k t J C D)

include b

theorem divisor : 0 < D := (by decide : 0 < 9).trans_le b.divisor_nine

theorem cost_le : 20*C*k ≤ 157*N :=
  (Nat.mul_le_mul_right _ (le_max_left _ _)).trans b.few

theorem loss_le : 270*D*k ≤ 157*N :=
  (Nat.mul_le_mul_right _ (le_max_right _ _)).trans b.few

theorem blocks_le : k ≤ N := by
  have := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 270
    (show 1 ≤ D from b.divisor))).trans b.loss_le
  omega

theorem order_le : 1000 * (J + 1) ≤ t := by
  have := b.short
  rw [Nat.mul_assoc, Nat.add_mul] at this
  omega

theorem order_blocks_le : J + 1 ≤ N * (J + 1) := by
  simpa using Nat.mul_le_mul_right (J + 1) (show 1 ≤ N from b.blocks)

theorem low :
    3 * (J + 1) + N * lowCost t J C D + k * (C * t) ≤ (D - 1) * (N * t) := by
  have hd : D - 9 + 8 = D - 1 := by have := b.divisor_nine; omega
  have h₁ := Nat.mul_le_mul_left N b.short
  have h₂ := Nat.mul_le_mul_right t b.cost_le
  have h₃ := b.order_blocks_le
  have h₄ := congrArg (fun x => x * (N * t)) hd
  have h₅ := Nat.mul_le_mul_left N (Nat.mul_div_le t 10)
  have h₆ := Nat.mul_le_mul_left N (show 1 ≤ J + 1 by omega)
  unfold lowCost
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, Nat.zero_le (D * k * t), Nat.zero_le (k * t),
    Nat.zero_le (N * (J + 1) * C), Nat.zero_le (N * (J + 1)), Nat.zero_le (N * t)]

theorem high :
    3 * (J + 1) + N * (C * t) ≤ (C + 2) * (N * t) := by
  have h := Nat.mul_le_mul_left N b.order_le
  linarith only [h, b.order_blocks_le, Nat.zero_le (N * (J + 1))]

omit b in
theorem exponent_upper : exponent N k t J D ≤ D * (N * t) :=
  calc
    _ ≤ N * (D * t) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = _ := Nat.mul_left_comm _ _ _

theorem exponent_lower :
    10 * D * (N * t) ≤ 10 * (exponent N k t J D - J) + 6 * N * t := by
  have h₁ := Nat.mul_le_mul_left N b.order_le
  have h₂ := Nat.mul_le_mul_right t b.loss_le
  have h₃ := b.order_blocks_le
  have h₄ := Nat.mul_le_mul_right (D * t) (show N ≤ (N - k) + k by omega)
  have h₅ := Nat.mul_le_mul_left (N - k) (show D * t ≤ D * t - 2 * J + 2 * J by omega)
  have h₆ := Nat.mul_le_mul_right (2 * J) (Nat.sub_le N k)
  have h₇ : exponent N k t J D ≤ exponent N k t J D - J + J := by omega
  unfold exponent at *
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Nat.zero_le (N * t),
    Nat.zero_le (C * k * t), Nat.zero_le (k * t), Nat.zero_le N, Nat.zero_le J]

end Budget
end Singmaster.Majority
