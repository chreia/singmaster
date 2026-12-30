module

public import Pascal.Prices.Slope

/-!
# Fixed geometry and dyadic mask sizes

The error rates are fixed by the allowed fraction of bad channels. The
horizontal scale and the ordinate precede all mask and alphabet choices.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real

def fraction (Q : ℕ) : ℝ := 1 / (4*(Q:ℝ))
def rate : ℝ := 1/150
def saving (β : ℝ) : ℝ := rate*β/4
def finalRate (β : ℝ) : ℝ := 2*(2*saving β+200)/β

def factor (g : ℕ) : ℝ := 4^g
def horizontal (g : ℕ) : ℝ := 2*factor g

/-- The path at level j starts at exponent 4*base j, using inverse
aperture 2^aperture j. -/
def aperture (j : ℕ) : ℕ := 2*4^j
def base (j : ℕ) : ℕ := 8*aperture j
def boxExp (j : ℕ) : ℕ := 4*base j
def budget (j : ℕ) : ℕ := 3*boxExp j
def maskCard (j : ℕ) : ℕ := (2^boxExp j)^4

variable {β τ ratio n lv lb : ℝ} {Q N g j A : ℕ}

theorem fraction_pos (hQ : 0 < Q) : 0 < fraction Q := by unfold fraction; positivity

theorem fraction_bound (hQ : 0 < Q) (N : ℕ) :
    fraction Q * (↑(4*N):ℝ) ≤ (↑(N/Q):ℝ) + 1 := by
  have hb : (N:ℝ) ≤ (Q:ℝ)*(↑(N/Q:ℕ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ N hQ).le
  rw [fraction, div_mul_eq_mul_div, div_le_iff₀ (by positivity), Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hb]

theorem rate_pos : 0 < rate := by unfold rate; norm_num

theorem saving_pos (hb : 0 < β) : 0 < saving β := by
  unfold saving
  exact div_pos (mul_pos rate_pos hb) (by norm_num)

theorem finalRate_pos (hb : 0 < β) : 0 < finalRate β := by
  have := saving_pos hb
  unfold finalRate
  positivity

theorem factor_ge (g : ℕ) : 1 ≤ factor g := one_le_pow₀ (by norm_num)

theorem horizontal_pos (g : ℕ) : 0 < horizontal g := by
  unfold horizontal
  linarith [factor_ge g]

structure Calibration (β : ℝ) (g : ℕ) (τ : ℝ) : Prop where
  bad_pos : 0 < β
  common : 2*saving β ≤ rate*β/2
  individual : 2*saving β+200 ≤ finalRate β*β/2
  scale : finalRate β ≤ rate*factor g
  ordinate : 0 < τ
  small : τ ≤ 1
  save : (factor g+302)*τ ≤ saving β

theorem boxExp_eq (j : ℕ) : boxExp j = 4^(j+3) := by
  rw [boxExp, base, aperture, pow_add]
  ring

theorem budget_eq (j : ℕ) : budget j = 96*aperture j := by
  unfold budget boxExp base
  ring

theorem aperture_mono (j g : ℕ) : aperture j ≤ aperture (j+g) := by
  unfold aperture
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j g))

theorem budget_pos (j : ℕ) : 0 < budget j := by rw [budget_eq, aperture]; positivity

theorem mask_card_pos (j : ℕ) : 0 < maskCard j := by unfold maskCard; positivity

theorem mask_log (j : ℕ) : log (maskCard j) ≤ (budget j:ℝ) := by
  have h₂ : log 2 ≤ 3/4 := by
    have h := log_le_log (by norm_num) (show (2:ℝ) ≤ (13/12:ℝ)^9 by norm_num)
    rw [log_pow] at h
    norm_num at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 13/12)]
  simp only [budget, maskCard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (boxExp j)),
    Nat.cast_nonneg (α := ℝ) (boxExp j)]

theorem mask_log_pos (j g : ℕ) : log (maskCard (j+g)) ≤ factor g * (budget j:ℝ) := by
  apply (mask_log _).trans_eq
  simp only [factor, budget_eq, aperture, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem mask_bounds (j g : ℕ) :
    (maskCard j:ℝ) ≤ exp (factor g * budget j) ∧
    (maskCard (j+g):ℝ) ≤ exp (factor g * budget j) := by
  have h := (mask_log j).trans (le_mul_of_one_le_left (by positivity) (factor_ge g))
  exact ⟨(log_le_iff_le_exp (Nat.cast_pos.mpr (mask_card_pos j))).mp h,
    (log_le_iff_le_exp (Nat.cast_pos.mpr (mask_card_pos (j+g)))).mp (mask_log_pos j g)⟩

/-- `A` may dominate all fixed constants in the error bounds and
`ratio` is a logarithmic bound on the packet dimension ratio. -/
structure BaseScale (β τ : ℝ) (g A j : ℕ) (ratio : ℝ) : Prop where
  large : 2*A ≤ aperture j
  first_cost : 3/2*(rate*budget j) ≤ (aperture j:ℝ)-A
  last_cost : 3/2*(finalRate β*budget j) ≤ (aperture (j+g):ℝ)-A
  patterns : log 3 ≤ saving β*budget j
  padding : log 2 ≤ 2*budget j
  entropy : (2+horizontal g)*ratio ≤ τ^2*budget j

theorem BaseScale.packet (c : BaseScale β τ g A j ratio)
    (hn : 0 ≤ n) (hv : lv ≤ lb + ratio) :
    (2+horizontal g)*n*(lv-lb) ≤ τ^2*(n*budget j) := by
  have hp := horizontal_pos g
  have h : lv-lb ≤ ratio := sub_le_iff_le_add'.mpr hv
  linarith only [mul_le_mul_of_nonneg_left c.entropy hn,
    mul_le_mul_of_nonneg_left h (show 0 ≤ (2+horizontal g)*n by positivity)]

end Singmaster.Prices
