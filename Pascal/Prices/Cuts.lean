module

public import Pascal.Prices.Charges
public import Pascal.Cuts.Main

/-!
# The three cut prices at the fixed parameters
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real Products Packet Cuts Fintype

variable {σ : Plan} {j g q p d : ℕ} {τ W K : ℝ}

theorem ratio_cost {x : ℕ} (σ : Plan) (hd : 0 < d) (hx : x ≤ σ.ratio*d) :
    (x:ℝ) ≤ exp (log d + log σ.ratio) := by
  rw [exp_add, exp_log (Nat.cast_pos.mpr hd), exp_log (Nat.cast_pos.mpr σ.ratio_pos), mul_comm]
  exact_mod_cast hx

namespace Tuned

variable (z : Tuned σ j g τ W K)
include z

theorem tag_cost {x y : ℕ} (hd : 0 < d) (hx : x*y ≤ σ.m^2*d) :
    (x:ℝ)*y ≤ exp ((log d + log σ.ratio) + 200*((σ.channels:ℝ)*budget j)) := by
  have hm : (σ.m:ℝ)^2 ≤ exp (200*((σ.channels:ℝ)*budget j)) := by
    apply (log_le_iff_le_exp (by exact pow_pos (Nat.cast_pos.mpr z.m_pos) 2)).mp
    rw [z.length]
    exact log_word_sq _ _
  have hy : (d:ℝ) ≤ exp (log d + log σ.ratio) :=
    ratio_cost _ hd (Nat.le_mul_of_pos_left _ σ.ratio_pos)
  rw [exp_add, mul_comm (exp _)]
  exact le_trans (by exact_mod_cast hx) (mul_le_mul hm hy (Nat.cast_nonneg _) (exp_pos _).le)

omit z in
theorem fraction_cut : fraction σ.Q * σ.channels ≤ (σ.errors:ℝ) + 1 :=
  fraction_bound (show 0 < σ.Q from Nat.pow_pos (by decide : 0 < 4)) _

variable {F Λ J L P R S X Y ι A N : Type*} [Field F]
    [Fintype Λ] [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    [Fintype A] [Fintype N] [Fact p.Prime]
    {T : Bank F Λ ι X Y (Small p (q*p)) (Ambient p (σ.channelCost*q*p)) A N}
    {O : Features F Λ J L P R S} {a b k : ℕ}

theorem prices (hq : 0 < q) (hd : 0 < d) (hi : card ι = σ.channels)
    (o : Slices O a b k)
    (D : Nonempty (T.Repair
      (allowance p (σ.channelCost*q*p) (q*p) (card X) (prefixRate σ.channelCost j))
      (allowance p (σ.channelCost*q*p) (q*p) (card X) (individualRate σ.channelCost j g))))
    (ha : a ≤ σ.ratio*d) (hb : b ≤ σ.ratio*d) (ht : card Λ*k ≤ σ.m^2*d)
    (hA : card A ≤ maskCard j) (hN : card N ≤ maskCard (j+g))
    (hne : rectangle O (T.error σ.errors) ≠ 0) :
    ∃ r₁ r₂ r₃ : ℕ, ThreeCuts (rectangle O (T.error σ.errors)) r₁ r₂ r₃ ∧
      0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧
      log r₁ ≤ σ.channels * (log (card X) + log (card (Small p (q*p)))) +
        (log d + log σ.ratio) - saving (fraction σ.Q)*(σ.channels*(budget j:ℝ)) ∧
      log r₂ ≤ σ.channels * log (card (Ambient p (σ.channelCost*q*p))) +
        (log d + log σ.ratio) ∧
      log r₃ ≤ (log d + log σ.ratio) + (factor g+202)*(σ.channels*(budget j:ℝ)) := by
  obtain ⟨D⟩ := D
  have hf : fraction σ.Q * card ι ≤ (σ.errors:ℝ) + 1 := hi.symm ▸ fraction_cut
  have hc := z.calibration
  have hL : (card Λ:ℝ)*k ≤ exp ((log d + log σ.ratio)+200*((card ι:ℝ)*budget j)) := by
    rw [hi]
    exact z.tag_cost hd ht
  obtain ⟨h₁,h₂⟩ := mask_bounds j g
  have hA' := (Nat.cast_le.mpr hA).trans h₁
  have hN' := (Nat.cast_le.mpr hN).trans h₂
  have hs := error_prices o D (Nat.cast_nonneg (budget j)) rate_pos.le
    (finalRate_pos hc.bad_pos).le hf hc.common hc.individual z.masks.patterns
    z.masks.padding (z.first_rank p (card X) hq) (z.last_rank p (card X) hq)
    (ratio_cost _ hd ha) (ratio_cost _ hd hb) hL hA' hN' hne
  rw [hi,Nat.cast_mul, log_mul (Nat.cast_pos.mpr card_pos).ne'
    (Nat.cast_pos.mpr card_pos).ne'] at hs
  exact hs

end Tuned
end Singmaster.Prices
