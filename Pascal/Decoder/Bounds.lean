module

public import Pascal.Decoder.Frame
import Mathlib.Tactic.Linarith

/-!
# Integer bounds for a single block
-/

@[expose] public section

namespace Singmaster.Decoder

open Majority Products

/-- Width and order requirements on the scalar pair and the four-variable
ordinary scale. D is the parameter before adding 382 to the divisor. -/
structure Slack (t J D U c L : ℕ) : Prop where
  scale : 20 * U ≤ L
  room : 4 * U + 2 * (D + 382) + 8 ≤ c
  time : 0 < t
  order : J ≤ t

namespace Slack

variable {t J D U c L : ℕ} (b : Slack t J D U c L)

include b

theorem row_v (m n : ℕ) : 2 * (t * U) * (m * n) ≤ t * scale4 m n L := by
  unfold scale4
  have h := Nat.mul_le_mul_left (t * m * n) ((show 2*U ≤ 20*U by omega).trans b.scale)
  linarith only [h]

theorem short_row (m n : ℕ) :
    2 * (t * U) * (m * n) ≤ (t/10 + 1) * scale4 m n L := by
  have h₁ := Nat.mul_le_mul_right (2 * U * m * n) (show t ≤ 10*(t/10 + 1) by omega)
  have h₂ := Nat.mul_le_mul_left ((t/10 + 1) * m * n) b.scale
  unfold scale4
  linarith only [h₁, h₂]

theorem low_row (m n : ℕ) :
    (t * (D + 373) + J * (2*U)) * scale4 m n L + 2 * (t * U) * (m * n) ≤
      lowCost t J c (D + 382) * scale4 m n L := by
  have hc : 2*U ≤ c := by have := b.room; omega
  have h : t * (D + 373) + J * (2*U) + (t/10 + 1) ≤ lowCost t J c (D + 382) := by
    rw [lowCost, show D + 382 - 9 = D + 373 by omega]
    linarith only [Nat.mul_le_mul_left J hc, Nat.zero_le (J * c), Nat.zero_le c, Nat.zero_le t]
  exact (Nat.add_le_add_left (b.short_row m n) _).trans (by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h)

theorem high_row (m n : ℕ) :
    (D + 382) * t * scale4 m n L +
      ((D + 382) * t * scale4 m n L +
       (t * (U + U) * scale4 m n L + 2 * (t * U) * (m * n))) ≤
      c * t * scale4 m n L := by
  have h : (D + 382) * t + ((D + 382) * t + (t * (U + U) + t)) ≤ c * t := by
    linarith only [Nat.mul_le_mul_right t b.room, Nat.zero_le (U * t), Nat.zero_le t]
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (b.row_v m n) _) _) _).trans ?_
  simp only [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ h

theorem witt (p : ℕ) :
    J * p + ((4 + 4 * (t * U)) * p + 2 * J * p) ≤ c * t * p := by
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by
    linarith only [b.order, b.time, Nat.mul_le_mul_right t b.room, Nat.zero_le (D*t)])

end Slack
end Singmaster.Decoder
