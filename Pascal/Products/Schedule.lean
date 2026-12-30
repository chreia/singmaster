module

public import Pascal.Products.Binary

/-!
# Exact scheduling of the repeated ordinary blocks

The block count N, the order denominator P and the error denominator Q
divide the specified scales. The block power is H/N, the ordinary order
is (H/N)/P, and the allowed number of bad blocks is N/Q.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {H N P Q C D t n j d : ℕ}

structure BlockSchedule (H N P Q C D : ℕ) : Prop where
  positive : 0 < H
  blocks : 0 < N
  divisor_nine : 9 ≤ D
  order : 80*(C+25) ≤ P
  error : max (20*C) (270*D) ≤ 157*Q
  exactHeight : N*P ∣ H
  exactErrors : Q ∣ N

theorem dyadic_schedule (hD : 9 ≤ D) (hP : 80*(C+25) ≤ 4^j)
    (hQ : max (20*C) (270*D) ≤ 157*4^d) (hd : d ≤ n) (hn : n+j ≤ heightIndex t) :
    BlockSchedule (dataHeight t) (4^n) (4^j) (4^d) C D :=
  ⟨height_pos _, Nat.pow_pos (by decide), hD, hP, hQ,
    by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow 4 hn, Nat.pow_dvd_pow 4 hd⟩

namespace BlockSchedule

variable (b : BlockSchedule H N P Q C D)

include b

theorem order_pos : 0 < P := by have := b.order; omega

theorem error_pos : 0 < Q := by have := b.error; have := b.divisor_nine; omega

theorem blocks_dvd : N ∣ H := (dvd_mul_right _ _).trans b.exactHeight

theorem order_dvd : P ∣ H/N :=
  (Nat.dvd_div_iff_mul_dvd b.blocks_dvd).mpr b.exactHeight

theorem total : N*(H/N) = H := Nat.mul_div_cancel' b.blocks_dvd

theorem order_exact : P*(H/N/P) = H/N := Nat.mul_div_cancel' b.order_dvd

theorem errors_exact : Q*(N/Q) = N := Nat.mul_div_cancel' b.exactErrors

theorem power_pos : 0 < H/N := Nat.div_pos (Nat.le_of_dvd b.positive b.blocks_dvd) b.blocks

theorem power_ge : P ≤ H/N := Nat.le_of_dvd b.power_pos b.order_dvd

theorem jet_pos : 0 < H/N/P := Nat.div_pos b.power_ge b.order_pos

theorem jet_total : N*P*(H/N/P) = H := by rw [Nat.mul_assoc, b.order_exact, b.total]

theorem jet_window : H/N ≤ P*(H/N/P+1) := (Nat.lt_mul_div_succ _ b.order_pos).le

theorem budget : Budget N (N/Q) (H/N) (H/N/P) C D := by
  refine ⟨b.blocks, b.divisor_nine, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right (H/N/P) b.order
    rw [b.order_exact] at h
    have h₁ : H/N/P+1 ≤ 2*(H/N/P) := by have := b.jet_pos; omega
    exact (Nat.mul_le_mul_left (40*(C+25)) h₁).trans
      ((le_of_eq (by ring : 40*(C+25)*(2*(H/N/P)) = 80*(C+25)*(H/N/P))).trans h)
  · exact (Nat.mul_le_mul_right _ b.error).trans_eq (by rw [Nat.mul_assoc, b.errors_exact])

theorem jet_cap {A p : ℕ} (ha : 4*A*P ≤ H/N*p) : 4*A ≤ H/N/P*p := by
  apply Nat.le_of_mul_le_mul_left _ b.order_pos
  rw [Nat.mul_comm P (4*A), ← Nat.mul_assoc, b.order_exact]
  exact ha

theorem order_le : 3*(H/N/P+1) ≤ H := (budget_order_le b.budget).trans_eq b.total

end BlockSchedule

theorem dyadic_power (hd : d ≤ n) : 4^n / 4^d = 4^(n-d) := by
  conv_lhs => rw [← Nat.pow_sub_mul_pow 4 hd]
  exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 4))

theorem choose_dyadic (K : ℕ) : ∃ j : ℕ, K ≤ 4^j :=
  ⟨Nat.clog 4 K, Nat.le_pow_clog (by decide) K⟩

end Singmaster.Products
