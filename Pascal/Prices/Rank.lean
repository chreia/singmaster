module

public import Pascal.Prices.Selection
public import Pascal.Transport.DyadicPass
public import Pascal.Packet.Rates

/-!
# Uniform rank savings at every channel and certificate prime
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real Products Hermite Packet Fintype

namespace Tuned

variable {σ : Plan} {j g : ℕ} {τ W K : ℝ} (z : Tuned σ j g τ W K)
variable {q : ℕ}

include z

theorem initial_large : fixedLoss σ.channelCost ≤ aperture j := by
  have h := z.masks.large
  omega

theorem degree : 2*σ.channelCost ≤ aperture j := (le_max_left _ _).trans z.initial_large

theorem first_rank (p n : ℕ) [Fact p.Prime] (hq : 0 < q) :
    (allowance p (σ.channelCost*q*p) (q*p) n (prefixRate σ.channelCost j):ℝ) ≤
      ↑(n * card (Small p (q*p))) * exp (-(rate*budget j)) :=
  allowance_packet hq (show q ≤ 1*q by omega)
    (show prefixRate σ.channelCost j ≤ (pathLoss (lossConst σ.channelCost 1):ℚ)/2^aperture j
      from le_rfl)
    (common_loss_le _) z.initial_large z.masks.first_cost

theorem last_rank (p n : ℕ) [Fact p.Prime] (hq : 0 < q) :
    (allowance p (σ.channelCost*q*p) (q*p) n (individualRate σ.channelCost j g):ℝ) ≤
      ↑(n * card (Small p (q*p))) * exp (-(finalRate (fraction σ.Q)*budget j)) :=
  allowance_packet hq (show q ≤ 1*q by omega)
    (show individualRate σ.channelCost j g ≤
      (passLoss (lossConst σ.channelCost 1):ℚ)/2^aperture (j+g) from le_rfl)
    (pass_loss_le _) (z.initial_large.trans (aperture_mono _ _)) z.masks.last_cost

theorem packet_cost (p : ℕ) [Fact p.Prime] (hq : 0 < q) :
    let lb := log (card (Small p (q*p)))
    let lv := log (card (Ambient p (σ.channelCost*q*p)))
    lb ≤ lv ∧ (2+horizontal g)*σ.channels*(lv-lb) ≤ τ^2*((σ.channels:ℝ)*budget j) := by
  have hd : q*p ≤ σ.channelCost*q*p :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ σ.channelCost_pos)
  constructor
  · exact log_le_log (Nat.cast_pos.mpr card_pos)
      (Nat.cast_le.mpr ((small_count hd).trans allowed_count))
  · exact z.masks.packet (Nat.cast_nonneg _)
      (ambient_log hq le_rfl (show q*p ≤ 1*(q*p) by omega))

theorem m_pos : 0 < σ.m := z.length.symm ▸ word_pos _ _

theorem word_bounds :
    50*((σ.channels:ℝ)*budget j) ≤ log σ.m ∧
      log σ.m ≤ 100*((σ.channels:ℝ)*budget j) := by
  rw [z.length]
  exact log_word _ _

theorem tag_bound {x : ℕ} (hx : x ≤ σ.m^2) :
    log x ≤ 200*((σ.channels:ℝ)*budget j) := by
  by_cases h : x = 0
  · rw [h,Nat.cast_zero, log_zero]
    positivity
  apply le_trans (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
    (Nat.cast_le.mpr hx))
  rw [Nat.cast_pow,z.length]
  exact log_word_sq _ _

end Tuned
end Singmaster.Prices
