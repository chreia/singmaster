module

public import Pascal.Final.Logarithms
public import Pascal.Final.Wires

/-!
# Scalar comparison levels

The comparison level for the entire test is fixed before the certificate
prime. At that prime the two errors share the remaining allowance after
the other positions and the active labels have been charged.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Final.Data

open Real Fintype Prices Products

variable {σ : Plan} {t n m n' m' j g p : ℕ} {τ W K : ℝ}
  {h : Left t n m} {h' : Left t n' m'} (d : Data σ j g τ W K h h')

/-- Contribution of the two endpoint masks and the intervening wire. -/
def maskPrice : ℝ :=
  √(1+τ^2) * log (card d.NegMask) + log (card d.bank.Wire) +
    √((horizontal g)^2+τ^2) * log (card d.PosMask)

/-- Value of the same expression when the ordinate is zero. -/
def flatMask : ℝ :=
  log (card d.NegMask) + log (card d.bank.Wire) +
    horizontal g * log (card d.PosMask)

/-- One level for all three parts of the position test. -/
def scalar (wR u₀ : ℝ) : ℝ :=
  slope (Z σ.m u₀ (P d.maskPrice wR (log (tagSize σ t m m')))
    (2+horizontal g) (log σ.m))
    (τ^2*((σ.channels:ℝ)*budget j)) W (log σ.ratio) K

def errorCap (wR wS u₀ : ℝ) (p : ℕ) [Fact p.Prime] : ℝ :=
  d.scalar wR u₀ + (2+horizontal g)*log (card (d.Output p)) -
    ((σ.m-1 : ℕ)*u₀+K) - wS*log σ.m

theorem neg_log :
    log (card d.NegMask) = σ.channels * log (maskCard j) := by
  rw [d.neg_card, Nat.cast_pow, Real.log_pow]

theorem pos_log :
    log (card d.PosMask) = σ.channels * log (maskCard (j+g)) := by
  rw [d.pos_card, Nat.cast_pow, Real.log_pow]

theorem maskPrice_eq :
    d.maskPrice = mask σ.channels √(1+τ^2) √((horizontal g)^2+τ^2)
      (log (indexSize d.bank)) (log (maskCard j)) (log (maskCard (j+g))) := by
  rw [maskPrice, d.neg_log, d.pos_log, d.wire_log]
  simp only [mask, mul_assoc]

theorem flatMask_eq :
    d.flatMask = mask σ.channels 1 (horizontal g)
      (log (indexSize d.bank)) (log (maskCard j)) (log (maskCard (j+g))) := by
  rw [flatMask, d.neg_log, d.pos_log, d.wire_log]
  simp only [mask, mul_assoc, one_mul]

theorem mask_difference :
    d.maskPrice - d.flatMask ≤ τ^2*((σ.channels:ℝ)*budget j) := by
  rw [d.maskPrice_eq, d.flatMask_eq]
  have h : factor g ≤ horizontal g := by
    unfold horizontal
    linarith only [factor_ge g]
  exact mask_loss _ (Nat.cast_nonneg _) (horizontal_pos g) le_rfl le_rfl
    (log_natCast_nonneg _) (log_natCast_nonneg _) (mask_log _)
    ((mask_log_pos _ _).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

variable {wR wS wT u₀ : ℝ}

include d

theorem ordinary_nonneg (hR : 1+horizontal g+τ ≤ wR) : 0 ≤ wR := by
  have hτ := d.tuned.calibration.ordinate
  have hg := horizontal_pos g
  exact (by positivity : 0 ≤ 1+horizontal g+τ).trans hR

theorem active_bound
    (hs : wS ≤ (1+(1+horizontal g)+τ+horizontal g+1+√(1+τ^2))/2) :
    wS ≤ (2+horizontal g)+τ := by
  have he := tour_le (horizontal g) d.tuned.calibration.ordinate.le
  exact hs.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by rw [mul_comm]; exact he))

theorem reader_bound
    (ht : wT = (√(4+τ^2)+√((horizontal g)^2+τ^2)+(2+horizontal g))/2) :
    (2+horizontal g)+τ^2/10 ≤ wT :=
  (triangle_ge (horizontal g) d.tuned.calibration.ordinate.le
    d.tuned.calibration.small).trans_eq ht.symm

theorem errorCap_add (wR wS u₀ : ℝ) (p : ℕ) [Fact p.Prime] :
    d.errorCap wR wS u₀ p + ((σ.m-1 : ℕ)*u₀+K) + wS*log σ.m ≤
      d.scalar wR u₀ + (2+horizontal g)*log (card (d.Output p)) := by
  unfold errorCap
  exact le_of_eq (by abel)

end Singmaster.Final.Data

