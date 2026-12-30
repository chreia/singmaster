module

public import Wide.FixedWide.Expansions

/-!
# Integer inequalities for the coded representatives
-/

@[expose] public section

namespace Singmaster.FixedWide

open Majority Products

variable {k D U c T J p : ℕ}

structure Slack (k D U c T J : ℕ) : Prop where
  enough : cost k D U ≤ c
  time : 0 < T
  order : J ≤ T

namespace Slack

variable (s : Slack k D U c T J)
include s

theorem room : 2*(D+382)+(U+U+U+1) ≤ c := by
  have hh : 16*(D+U+400) ≤ cost k D U := by
    unfold cost
    apply Nat.mul_le_mul_right
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact (show 2*(D+382)+(U+U+U+1) ≤ 16*(D+U+400) by
    linarith only [Nat.zero_le D, Nat.zero_le U]).trans (hh.trans s.enough)

theorem residual : totalWidth k D U + 7 ≤ c := by
  apply le_trans _ s.enough
  unfold cost totalWidth widthCost
  linarith only [Nat.zero_le (k*D), Nat.zero_le (k*U), Nat.zero_le k, Nat.zero_le D,
    Nat.zero_le U]

theorem low : lowRow T J D U ≤ lowCost T J c (D+382) := by
  unfold lowRow lowCost
  rw [Nat.mul_comm T]
  have h := s.room
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul (by omega) (by omega))

theorem high : (D+382)*T + highRow T D U ≤ c*T := by
  unfold highRow
  apply le_trans _ (Nat.mul_le_mul_right T s.room)
  exact le_of_eq (by ring)

theorem witt (p : ℕ) :
    J*p + ((T*(totalWidth k D U*p) + 4*p) + 2*J*p) ≤ c*T*p := by
  rw [← Nat.mul_assoc T, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  apply Nat.mul_le_mul_right
  linarith only [Nat.mul_le_mul_right T s.residual, s.time, s.order]

theorem degreeA (r : ℕ) :
    0 + lowRow T J D U * r ≤ lowCost T J c (D+382) * r := by
  rw [Nat.zero_add]
  exact Nat.mul_le_mul_right _ s.low

theorem degreeB (r : ℕ) :
    0 + (((D+382)*T - 2*J)*r + highRow T D U*r) ≤ c*T*r := by
  rw [Nat.zero_add, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ ((Nat.add_le_add_right (Nat.sub_le _ _) _).trans s.high)

theorem degreeH (r : ℕ) :
    0 + highRow T D U*r ≤ c*T*r := by
  rw [Nat.zero_add]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans s.high)

end Slack
end Singmaster.FixedWide
