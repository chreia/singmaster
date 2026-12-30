module

public import Pascal.Products.Channel

/-!
# Integer budgets for the joint decoder

The time for a joint test is the original total height plus twice the
joint order. The same aperture handles every channel, including those
counted among the errors.
-/

@[expose] public section

namespace Singmaster.Growing

open Products

variable (σ : Plan) (t : ℕ)

def joint := 2 * σ.blocks * σ.jet t
def time := dataHeight t + 2 * joint σ t
def divisor := Majority.exponent σ.blocks σ.errors (σ.power t) (σ.jet t) σ.D
def aperture := σ.C * σ.P * σ.packet t
def bracket (c : ℕ) := c * time σ t

theorem jet_le_joint : σ.jet t ≤ joint σ t :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 4)))

theorem time_pos : 0 < time σ t := Nat.add_pos_left (height_pos t) _

theorem joint_le_time : joint σ t ≤ time σ t :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_left _ _)

theorem packet_size (p : ℕ) :
    σ.packet t * p + 2 * aperture σ t * p ≤ σ.channelCost * σ.packet t * p := by
  unfold aperture Plan.channelCost
  linarith only [Nat.zero_le (σ.C * σ.P * σ.packet t * p)]

variable {σ t} {c : ℕ} (h : σ.Ready t)

include h

private theorem short :
    40 * (σ.C+1) * (σ.blocks * (σ.jet t + 1)) ≤ dataHeight t := by
  rw [mul_left_comm, ← h.total]
  exact Nat.mul_le_mul_left _ h.budget.short

private theorem joint_bound :
    joint σ t + 1 ≤ 2 * (σ.blocks * (σ.jet t + 1)) := by
  unfold joint
  linarith only [h.schedule.blocks]

theorem time_le : time σ t ≤ 2 * dataHeight t := by
  have he : 40 * (σ.blocks * (σ.jet t + 1)) ≤ dataHeight t :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos σ.C))).trans (short h)
  unfold time
  have := joint_bound h
  omega

theorem divisor_le :
    divisor σ t ≤ σ.D * time σ t - 2 * joint σ t := by
  have he : divisor σ t ≤ σ.D * dataHeight t := by
    rw [← h.total]
    exact Majority.Budget.exponent_upper
  have hd := Nat.le_mul_of_pos_left (2 * joint σ t) σ.divisor
  unfold time
  rw [Nat.mul_add]
  omega

theorem low_budget (hc : 1000 * (c + σ.D + 1) ≤ σ.C) :
    2 * (3 * (σ.jet t + 1) + Majority.lowCost (time σ t) (joint σ t) c σ.D) ≤
      (2 * σ.D - 1) * (σ.blocks * σ.power t) := by
  let L := σ.blocks * (σ.jet t + 1)
  have h₁ : σ.jet t + 1 ≤ L := h.budget.order_blocks_le
  have h₂ : joint σ t + 1 ≤ 2 * L := joint_bound h
  have h₃ : (σ.D-1) * joint σ t ≤ σ.D * (2*L) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
  have h₄ : (joint σ t + 1) * c ≤ 2*L*c := Nat.mul_le_mul_right c h₂
  have h₅ : (6 + 8 * (σ.D+c)) * L ≤ dataHeight t :=
    (Nat.mul_le_mul_right _ (show 6 + 8*(σ.D+c) ≤ 40*(σ.C+1) by omega)).trans (short h)
  have hs : 6*(σ.jet t+1) + 4*(σ.D-1)*joint σ t + 4*(joint σ t+1)*c ≤ dataHeight t := by
    linarith only [h₁,h₃,h₄,h₅]
  have hd := σ.divisor
  have he : 2*σ.D - 1 = 2*(σ.D-1)+1 := by omega
  rw [h.total, he]
  unfold Majority.lowCost time
  linarith only [hs]

theorem high_budget (hc : 1000 * (c + σ.D + 1) ≤ σ.C) :
    3 * (σ.jet t + 1) + (σ.D * time σ t - 2 * joint σ t - divisor σ t) +
      c * time σ t ≤ (σ.C+2) * (σ.blocks * σ.power t) := by
  have hs : 3 * (σ.jet t + 1) ≤ dataHeight t := h.schedule.order_le
  have hh : (σ.D+c)*time σ t ≤ σ.C * dataHeight t := by
    refine (Nat.mul_le_mul_left _ (time_le h)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : σ.D * time σ t - 2 * joint σ t - divisor σ t ≤ σ.D * time σ t :=
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  rw [h.total]
  linarith only [hs,hh,he,Nat.zero_le (dataHeight t)]

omit h in
theorem aperture_ge (σ : Plan) (t : ℕ) (hc : 1000 * (c + σ.D + 1) ≤ σ.C) :
    2 ≤ aperture σ t := by
  exact (show 2 ≤ σ.C by omega).trans ((Nat.le_mul_of_pos_right _ σ.P_pos).trans
    (Nat.le_mul_of_pos_right _ (σ.packet_pos t)))

theorem total_aperture : σ.channels * aperture σ t = σ.C * dataHeight t := by
  unfold aperture
  rw [← h.channel_total]
  ac_rfl

theorem bracket_le (hc : 1000 * (c + σ.D + 1) ≤ σ.C) :
    100 * bracket σ t c ≤ σ.channels * aperture σ t := by
  rw [total_aperture h, bracket]
  refine (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left c (time_le h))).trans ?_
  rw [← mul_assoc c, ← mul_assoc 100]
  exact Nat.mul_le_mul_right _ (by omega)

theorem channel_size (hq : 1 + 4*σ.P*σ.C ≤ σ.Q) (p : ℕ) :
    σ.channels * (σ.packet t * p) + σ.errors * (2 * aperture σ t * p) ≤
      joint σ t * p := by
  have he : 2 * σ.C * σ.P * σ.errors ≤ σ.blocks := by
    have he' : 2 * σ.C * σ.P ≤ σ.Q := by
      linarith only [hq,Nat.zero_le (σ.C*σ.P)]
    exact (Nat.mul_le_mul_right _ he').trans_eq h.schedule.errors_exact
  have hf := Nat.mul_le_mul_right (σ.packet t * p) he
  unfold aperture joint Plan.channels
  rw [h.jet_eq]
  linarith only [hf,Nat.zero_le (σ.blocks*σ.packet t*p)]

end Singmaster.Growing
