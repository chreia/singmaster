module

public import Pascal.Final.Costs
public import Pascal.Final.Ordinary

/-!
# The scalar position test

All ranks and packet dimensions are those of the scheduled banks.
One level works at every certificate prime, and the two errors use
the same residual allowance at each prime.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Final.Data

open Real Fintype Prices Products

variable {σ : Plan} {t n m n' m' j g p : ℕ} {τ W K : ℝ}
  {h : Left t n m} {h' : Left t n' m'} (d : Data σ j g τ W K h h')
  {wR wS wT u₀ hC hT hX : ℝ}

theorem tags_eq : card d.Tags = tagSize σ t m m' :=
  Nat.card_eq_fintype_card.symm

theorem helper_bound (hR : 1+horizontal g+τ ≤ wR)
    (hu : u₀ ≤ d.maskPrice + wR*log (card d.Diagonal)) :
    u₀ ≤ Prices.P d.maskPrice wR (log (tagSize σ t m m')) + wR*log σ.ratio := by
  have he := mul_le_mul_of_nonneg_left d.diagonal_log (d.ordinary_nonneg hR)
  rw [d.tags_eq, mul_add] at he
  rw [Prices.P, add_assoc]
  exact hu.trans (add_le_add_right he _)

theorem target_bound (hR : 1+horizontal g+τ ≤ wR)
    (hc : 2*d.flatMask - d.maskPrice + wR*log (card d.Retained) ≤ hC) :
    2*d.flatMask - d.maskPrice + wR*(log (tagSize σ t m m')-momentLoss) ≤ hC := by
  have he := mul_le_mul_of_nonneg_left d.retained_log (d.ordinary_nonneg hR)
  rw [d.tags_eq] at he
  exact (add_le_add_right he _).trans hc

/-- The retained tags force an ideal level strictly above the
comparison bound once the fixed losses have been subtracted. -/
theorem lower (hR₀ : 1+horizontal g+τ ≤ wR) (hR : wR ≤ W)
    (ht : wT = (√(4+τ^2)+√((horizontal g)^2+τ^2)+(2+horizontal g))/2)
    (hc : 2*d.flatMask - d.maskPrice + wR*log (card d.Retained) ≤ hC)
    (hi : hC + (σ.m-1 : ℕ)*u₀ + wT*log σ.m ≤ hT) :
    Z σ.m u₀ (Prices.P d.maskPrice wR (log (tagSize σ t m m')))
      (2+horizontal g) (log σ.m) + 3*(τ^2*((σ.channels:ℝ)*budget j)) -
        W*momentLoss ≤ hT := by
  rw [Nat.cast_pred d.tuned.m_pos, add_comm hC] at hi
  exact Prices.lower hR momentLoss_nonneg (d.reader_bound ht) d.tuned.word_bounds.1
    (log_natCast_nonneg _) d.mask_difference (d.target_bound hR₀ hc) hi

theorem impossible (hR₀ : 1+horizontal g+τ ≤ wR) (hR : wR ≤ W)
    (ht : wT = (√(4+τ^2)+√((horizontal g)^2+τ^2)+(2+horizontal g))/2)
    (hc : 2*d.flatMask - d.maskPrice + wR*log (card d.Retained) ≤ hC)
    (hi : hC + (σ.m-1 : ℕ)*u₀ + wT*log σ.m ≤ hT)
    (hp : hT ≤ d.scalar wR u₀ + W*log 3) : False :=
  Prices.impossible (d.lower hR₀ hR ht hc hi) hp d.tuned.separated

variable [Fact p.Prime]

/-- The actual output and its two extra legs fit the common level. -/
theorem actual (p : ℕ) [Fact p.Prime]
    (hR₀ : 1+horizontal g+τ ≤ wR) (hR : wR ≤ W)
    (hu : u₀ ≤ d.maskPrice + wR*log (card d.Diagonal))
    (hx : hX ≤ σ.m*u₀ + K) :
    hX + (2+horizontal g)*log σ.m + (2+horizontal g)*log (card (d.Input p)) ≤
      d.scalar wR u₀ + (2+horizontal g)*log (card (d.Output p)) := by
  have he := Prices.actual (lm := log σ.m) hR (log_natCast_nonneg σ.ratio)
    (d.helper_bound hR₀ hu) hx (d.packet_fraction (p := p)).2
  simpa only [d.input_log, d.output_log, scalar, mul_assoc] using he

/-- Both cut estimates use this bound. The right hand side is
independent of the ranks and the choice of helper labels. -/
theorem error (u₀ : ℝ) (hR₀ : 1+horizontal g+τ ≤ wR) (hR : wR ≤ W)
    (hs : wS ≤ (1+(1+horizontal g)+τ+horizontal g+1+√(1+τ^2))/2)
    {r₁ r₂ r₃ : ℕ} (hr : RankPrices d.bank p m m' r₁ r₂ r₃) :
    log r₁ + horizontal g * log r₂ + τ * log r₃ + log (card (d.Output p)) +
      √(1+τ^2) * log (card d.NegMask) +
      √((horizontal g)^2+τ^2) * log (card d.PosMask) ≤ d.errorCap wR wS u₀ p := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hr
  have he := Prices.error (m := (σ.m:ℝ)) (u₀ := u₀) (K := K)
    (L := √(1+τ^2)) (R := √((horizontal g)^2+τ^2))
    (lNeg := log (maskCard j)) (lPos := log (maskCard (j+g)))
    hR₀ hR (d.active_bound hs) (horizontal_pos _).le d.tuned.calibration.ordinate.le
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (log_natCast_nonneg _)
    (add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (log_natCast_nonneg _)
    d.tuned.word_bounds.2 d.tuned.calibration.save
    (d.packet_fraction (p := p)).1 (d.packet_fraction (p := p)).2
    le_rfl h₁ h₂ h₃
  rw [errorCap, le_sub_iff_add_le, le_sub_iff_add_le,
    add_right_comm _ (wS*log σ.m), Nat.cast_pred d.tuned.m_pos]
  simpa only [d.output_log, d.neg_log, d.pos_log, scalar, d.maskPrice_eq, mul_assoc] using he

/-- The same estimate with the midpoint distances left in the
numerator, before cancelling the factor of two. -/
theorem error_midpoint (u₀ : ℝ) (hR₀ : 1+horizontal g+τ ≤ wR) (hR : wR ≤ W)
    (hs : wS ≤ (1+(1+horizontal g)+τ+horizontal g+1+√(1+τ^2))/2)
    {r₁ r₂ r₃ : ℕ} (hr : RankPrices d.bank p m m' r₁ r₂ r₃) :
    (2*log r₁ + 2*horizontal g * log r₂ + 2*τ * log r₃)/2 +
      log (card (d.Output p)) + √(1+τ^2) * log (card d.NegMask) +
      √((horizontal g)^2+τ^2) * log (card d.PosMask) ≤ d.errorCap wR wS u₀ p := by
  rw [show (2*log r₁ + 2*horizontal g * log r₂ + 2*τ * log r₃)/2 =
    log r₁ + horizontal g * log r₂ + τ * log r₃ by ring]
  exact d.error u₀ hR₀ hR hs hr

theorem error_with_rest {hO : ℝ} {r₁ r₂ r₃ : ℕ}
    (hR₀ : 1+horizontal g+τ ≤ wR) (hR : wR ≤ W)
    (hs : wS ≤ (1+(1+horizontal g)+τ+horizontal g+1+√(1+τ^2))/2)
    (ho : hO ≤ (σ.m-1 : ℕ)*u₀+K) (hr : RankPrices d.bank p m m' r₁ r₂ r₃) :
    (log r₁ + horizontal g * log r₂ + τ * log r₃ + log (card (d.Output p)) +
      √(1+τ^2) * log (card d.NegMask) + √((horizontal g)^2+τ^2) * log (card d.PosMask)) +
      hO + wS*log σ.m ≤ d.scalar wR u₀ + (2+horizontal g)*log (card (d.Output p)) :=
  (add_le_add_left (add_le_add (d.error u₀ hR₀ hR hs hr) ho) _).trans
    (d.errorCap_add wR wS u₀ p)

end Singmaster.Final.Data

