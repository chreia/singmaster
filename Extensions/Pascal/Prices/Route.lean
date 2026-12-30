module

public import Pascal.Prices.Paths
public import Pascal.Transport.Route

/-!
# A dyadic route on the common alphabet
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Hermite Transport

variable {L q K k r B A W p ℓ b : ℕ}

structure Layout (L q K k r B : ℕ) : Prop where
  degree : 0 < L
  positive : 0 < q
  start : 0 < r
  wide : 2*L+3*r ≤ K
  divides : 2^(r+k) ∣ q
  last : 4*(K*4^k) ≤ B

theorem node_bound {U : ℕ} (L : ℕ) (hU : U ≤ q) :
    nodes L U ≤ 2*L*q^2 := by
  rw [nodes_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 2)

theorem node_cap (hL : 32*L ≤ b) (hq : q ≤ 4*b) : 2*L*q^2 ≤ b^3 := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 2)).trans
  exact (le_of_eq (show 2*L*(4*b)^2 = 32*L*b^2 by ring)).trans
    ((Nat.mul_le_mul_right (b^2) hL).trans_eq (by ring))

structure PacketData (L q A W p : ℕ) : Prop where
  pos : 0 < q
  lower : q ≤ W*A
  upper : A ≤ L*q
  large : 2*L*q^2 ≤ p

theorem PacketData.scale (h : PacketData L q A W p)
    (hd : 2^r ∣ q) (hw : W ≤ 2^r) : PacketScale L q A W p (2^r) :=
  let ho := Nat.le_of_dvd h.pos hd
  ⟨by positivity, ho, hw, h.lower, h.upper, (node_bound L ho).trans h.large⟩

namespace Layout

variable (z : Layout L q K k r B)

def route : Route (alphabet L q B) L q (4*k) :=
  ⟨radius K k, u r k, alphabet_pos z.degree z.positive _,
    path_order L z.divides z.last,
    spacing (A := 2*L) Nat.lt_two_pow_self.le z.wide z.start⟩

theorem first : z.route.first = 2^(4*K) := by
  change radius K k 0 = _
  rw [radius, w_zero]

theorem last_eq : z.route.last = 2^(4*(K*4^k)) := by
  change radius K k (Fin.last _) = _
  rw [radius, w_last]

theorem scales (hp : PacketData L q A W p) (hw : W ≤ 2^r) (i : Fin (4*k)) :
    PacketScale L q A W p (z.route.aperture i) :=
  hp.scale (u_dvd z.divides i) (hw.trans (Nat.pow_le_pow_right (by decide) (v_bounds _ _ i).1))

theorem nodes_small (i : Fin (4*k)) :
    nodes L (z.route.aperture i) ≤ 2*L*q^2 :=
  node_bound _ (Nat.le_of_dvd z.positive (u_dvd z.divides i))

theorem bits_ok (i : Fin (4*k)) :
    2+nodes L (z.route.aperture i)+z.route.radius i.succ ≤ 2^(stepBits K k i) :=
  step_bound (A := 2*L) Nat.lt_two_pow_self.le z.wide z.start i

theorem height : z.route.bits (stepBits K k) ≤ pathCost L r q (4*(K*4^k)) :=
  path_height _ _ _ _ _

theorem rate (W : ℕ) :
    z.route.rate W ≤ (pathLoss (lossConst L W):ℚ)/2^r :=
  path_rate _ _ _

theorem coprime (hℓ : ℓ.Prime) (hm : 2*L*q^2 < ℓ) :
    ℓ.Coprime z.route.denom :=
  z.route.denom_coprime hℓ (fun i => (z.nodes_small i).trans_lt hm)

theorem translated [Fact p.Prime] (hp : PacketData L q A W p) (hw : W ≤ 2^r) (g : Mask) :
    Estimate (packetMap p L q A)
      (fun i => g * canonical (alphabet L q B) (2^(4*K)) i)
      (fun i => g * canonical (alphabet L q B) (2^(4*(K*4^k))) i)
      z.route.main (pathCost L r q (4*(K*4^k))) ((pathLoss (lossConst L W):ℚ)/2^r) := by
  rw [← z.first, ← z.last_eq]
  exact (z.route.translated (z.scales hp hw) z.bits_ok g).mono z.height (z.rate _)

end Layout
end Singmaster.Prices
