module

public import Pascal.Hermite.Packet
public import Pascal.Packet.Ratios

/-!
# Explicit integer scales for the line bound

For inverse aperture u take 2Lu² nodes, order ⌊q/u⌋, and reserve
2Lu nodes for the extra polynomial degree. Both the total size and
the loss have bounds without rounding the node count.
-/

@[expose] public section

namespace Singmaster.Hermite

open Singmaster.Transport Singmaster.Packet

def nodes (L u : ℕ) : ℕ := 2*L*u*u
def kept (L u : ℕ) : ℕ := 2*L*u*(u-1)
def lossConst (L W : ℕ) : ℕ := 1+2*dimConst L W

variable {p q L u r W m k ν b c : ℕ}

theorem nodes_eq (L u : ℕ) : nodes L u = (2*L)*u^2 := by rw [nodes, sq, mul_assoc]

theorem kept_le (L u : ℕ) : kept L u ≤ nodes L u :=
  Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem kept_eq (L : ℕ) (hu : 0 < u) : kept L u + 2*L*u = nodes L u := by
  rw [kept, nodes, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hu]

theorem reserved_eq (L : ℕ) (hu : 0 < u) : u*(nodes L u-kept L u) = nodes L u := by
  rw [← kept_eq L hu, Nat.add_sub_cancel_left, kept_eq L hu, nodes, mul_comm u]

theorem orders_round (hu : 0 < u) (hqu : u ≤ q) :
    q ≤ 2*u*(q/u) ∧ u*(q/u+1) ≤ 2*q := by
  have h₁ := Nat.mul_div_le q u
  have h₂ := Nat.lt_mul_div_succ q hu
  have h₃ := Nat.mul_le_mul_left u (Nat.div_pos hqu hu)
  rw [Nat.mul_one] at h₃
  rw [Nat.mul_succ] at h₂ ⊢
  rw [mul_assoc]
  omega

theorem nodes_degree (L : ℕ) (hu : 0 < u) (hqu : u ≤ q) :
    kept L u * (q/u) + L*q ≤ nodes L u * (q/u) := by
  rw [← kept_eq L hu, Nat.add_mul]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left L (orders_round hu hqu).1).trans_eq
    (by ring)) _

theorem nodes_size (L q u : ℕ) : nodes L u * (q/u) ≤ 2*L*u*q := by
  rw [nodes, Nat.mul_assoc (2*L*u)]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem nodes_pos (hL : 0 < L) (hu : 0 < u) : 0 < nodes L u :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hL) hu) hu

private theorem loss_arith {C : ℕ} (ν : ℕ) (hk : k ≤ m) (hc : c ≤ b)
    (hm : u*(m-k) ≤ m) (hb : u*(b-c) ≤ 2*C*b) :
    u*(m*ν*b - k*ν*c) ≤ (1+2*C)*(m*ν*b) := by
  have he : m*ν*b-k*ν*c = (m-k)*ν*b + k*ν*(b-c) := by
    have h₁ := Nat.mul_le_mul_right b (Nat.mul_le_mul_right ν hk)
    have h₂ := Nat.mul_le_mul_left (k*ν) hc
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_sub]
    omega
  rw [he, Nat.mul_add, Nat.add_mul, one_mul]
  apply Nat.add_le_add
  · rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
  · rw [mul_left_comm]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) hb).trans_eq (by ring)

theorem orders_le (hu : 0 < u) (hw : W ≤ u) (hr : q ≤ W*r) : q/u ≤ r := by
  apply Nat.le_of_mul_le_mul_right _ hu
  exact (Nat.div_mul_le_self q u).trans (hr.trans ((Nat.mul_le_mul_right _ hw).trans_eq
    (mul_comm _ _)))

variable [Fact p.Prime]

theorem packet_loss (hu : 0 < u) (hqu : u ≤ q) (hw : W ≤ u)
    (hA : q ≤ W*r) (hr : r ≤ L*q) :
    u * (Fintype.card (Allowed p (L*q*p) (r*p)) -
      Fintype.card (Allowed p (L*q*p) ((r-q/u)*p))) ≤
        2*dimConst L W * Fintype.card (Allowed p (L*q*p) (r*p)) := by
  have hq := hu.trans_le hqu
  have hv := orders_le hu hw hA
  have hh := loss_ratio_packet (p := p) (r' := r-q/u) (L := L) hq le_rfl hA
  rw [Nat.sub_sub_self hv] at hh
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [mul_left_comm q u]
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  have hc := small_count (p := p) (Nat.mul_le_mul_right p hr)
  calc
    _ = dimConst L W * (u*(q/u+1)) * Fintype.card (Small p (r*p)) := by ring
    _ ≤ dimConst L W * (2*q) * Fintype.card (Allowed p (L*q*p) (r*p)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (orders_round hu hqu).2) hc
    _ = _ := by ring

theorem scaled_loss (hu : 0 < u) (hqu : u ≤ q) (hw : W ≤ u)
    (hA : q ≤ W*r) (hr : r ≤ L*q) :
    u * lineLoss p (L*q) (r*p) ((r-q/u)*p) (nodes L u) (kept L u) (q/u) ≤
      lossConst L W * (nodes L u * (q/u) * Fintype.card (Allowed p (L*q*p) (r*p))) :=
  loss_arith _ (kept_le _ _) (allowed_mono (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    (reserved_eq L hu).le (packet_loss hu hqu hw hA hr)

/-- The rank fraction is bounded by the fixed dimension constant divided
by the chosen inverse aperture u. The same bound holds for the rank
of the map recording every shift simultaneously. -/
theorem scaled_rank (g : Mask) (b : Bool) (hu : 0 < u) (hqu : u ≤ q) (hw : W ≤ u)
    (hA : q ≤ W*r) (hr : r ≤ L*q) (hp : nodes L u ≤ p) :
    u * Module.finrank (ZMod p) (allShifts p (L*q) (r*p) (nodes L u) (q/u) g b).range ≤
      lossConst L W * (nodes L u * (q/u) * Fintype.card (Allowed p (L*q*p) (r*p))) := by
  have ha : (r-q/u)*p + (q/u)*p ≤ r*p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (orders_le hu hw hA)]
  exact (Nat.mul_le_mul_left _ (rank_all g b (kept_le _ _) hp (nodes_degree L hu hqu) ha)).trans
    (scaled_loss hu hqu hw hA hr)

theorem scaled_lineCost (B : ℕ) (hu : 0 < u) (hqu : u ≤ q) (hw : W ≤ u)
    (hA : q ≤ W*r) (hr : r ≤ L*q) (hp : nodes L u ≤ p) :
    LineCost (maskSection p (L*q*p) (r*p)) (layer (nodes L u) (q/u)) B
      ((2+nodes L u+B)^(12*nodes L u*(q/u)))
      (lossConst L W * (nodes L u * (q/u) * Fintype.card (Allowed p (L*q*p) (r*p))) / u) := by
  have ha : (r-q/u)*p + (q/u)*p ≤ r*p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (orders_le hu hw hA)]
  intro g b t ht
  refine (lineCost B (kept_le _ _) hp (nodes_degree L hu hqu) ha g b t ht).mono le_rfl ?_
  rw [Nat.le_div_iff_mul_le hu, mul_comm]
  exact scaled_loss hu hqu hw hA hr

end Singmaster.Hermite
