module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Midpoint interpolation of four prices

Rows are the endpoint choices for the preceding coordinates. Columns are
the two endpoint choices for the final coordinate. Clipping row differences
at their arithmetic mean halves the correction to the desired midpoint.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Monomial

/-- The midpoint of the two row differences. -/
def center (a b c d : ℝ) : ℝ := ((a - b) + (c - d)) / 2

/-- A weighted interpolation score for a table with rows (a,b) and (c,d). -/
def score (γ a b c d : ℝ) : ℝ := (a + d) / 2 + γ * (b + c - a - d)

theorem score_initial (a b c d : ℝ) :
    score (1/4) a b c d = (a+b+c+d)/4 := by unfold score; ring

theorem score_shift (γ a b c d r : ℝ) :
    score γ (a+r) (b+r) (c+r) (d+r) = score γ a b c d + r := by unfold score; ring

theorem center_abs {a b c d h : ℝ} (hab : |a-b| ≤ h) (hcd : |c-d| ≤ h) :
    |center a b c d| ≤ h := by
  rw [abs_le] at hab hcd ⊢
  unfold center
  constructor <;> linarith

theorem left_abs {a b z h : ℝ} (hab : |a-b| ≤ h) (hz : |z| ≤ h) (r : ℝ) :
    |min a (b+z) + r - (b+r)| ≤ h := by
  rw [abs_le] at hab hz ⊢
  have hl : b-h ≤ min a (b+z) := le_min (by linarith) (by linarith)
  constructor <;> linarith [min_le_left a (b+z)]

theorem right_abs {a b z h : ℝ} (hab : |a-b| ≤ h) (hz : |z| ≤ h) (r : ℝ) :
    |a+r - (min b (a-z) + r)| ≤ h := by
  rw [abs_le] at hab hz ⊢
  have hl : a-h ≤ min b (a-z) := le_min (by linarith) (by linarith)
  constructor <;> linarith [min_le_left b (a-z)]

theorem left_valid {a b c d h : ℝ} (hab : |a-b| ≤ h) (hcd : |c-d| ≤ h) (r : ℝ) :
    |min a (b+center a b c d) + r - (b+r)| ≤ h ∧
    |min c (d+center a b c d) + r - (d+r)| ≤ h :=
  ⟨left_abs hab (center_abs hab hcd) r, left_abs hcd (center_abs hab hcd) r⟩

theorem right_valid {a b c d h : ℝ} (hab : |a-b| ≤ h) (hcd : |c-d| ≤ h) (r : ℝ) :
    |a+r - (min b (a-center a b c d) + r)| ≤ h ∧
    |c+r - (min d (c-center a b c d) + r)| ≤ h :=
  ⟨right_abs hab (center_abs hab hcd) r, right_abs hcd (center_abs hab hcd) r⟩


theorem cross_halved (a b c d : ℝ) :
    b + min c (d+center a b c d) - min a (b+center a b c d) - d = (b+c-a-d)/2 ∧
    min b (a-center a b c d) + c - a - min d (c-center a b c d) = (b+c-a-d)/2 := by
  rcases le_total (a-b) (c-d) with h | h
  · have ha : a ≤ b + center a b c d := by unfold center; linarith
    have hb : a - center a b c d ≤ b := by linarith
    have hc : d + center a b c d ≤ c := by unfold center; linarith
    have hd : d ≤ c - center a b c d := by linarith
    rw [min_eq_left ha, min_eq_right hb, min_eq_right hc, min_eq_left hd]
    unfold center
    constructor <;> ring
  · have ha : b + center a b c d ≤ a := by unfold center; linarith
    have hb : b ≤ a - center a b c d := by linarith
    have hc : c ≤ d + center a b c d := by unfold center; linarith
    have hd : c - center a b c d ≤ d := by linarith
    rw [min_eq_right ha, min_eq_left hb, min_eq_left hc, min_eq_right hd]
    unfold center
    constructor <;> ring

theorem left_score (γ a b c d r : ℝ) :
    score γ (min a (b+center a b c d) + r) (b+r) (min c (d+center a b c d) + r) (d+r) ≤
      score (γ/2) a b c d + r := by
  rw [score_shift, score, score, (cross_halved a b c d).1]
  linarith [min_le_left a (b+center a b c d)]

theorem right_score (γ a b c d r : ℝ) :
    score γ (a+r) (min b (a-center a b c d) + r) (c+r) (min d (c-center a b c d) + r) ≤
      score (γ/2) a b c d + r := by
  rw [score_shift, score, score, (cross_halved a b c d).2]
  linarith [min_le_left d (c-center a b c d)]


/-- A relation from four endpoint prices to one midpoint price. -/
abbrev TableLaw := ℝ → ℝ → ℝ → ℝ → ℝ → Prop

variable {F : TableLaw} {h base E : ℝ}

def PriceMono (F : TableLaw) : Prop :=
  ∀ ⦃a b c d x y : ℝ⦄, x ≤ y → F a b c d x → F a b c d y

def Initial (F : TableLaw) (h base : ℝ) : Prop :=
  ∀ ⦃a b c d : ℝ⦄, |a-b| ≤ h → |c-d| ≤ h → F a b c d ((a+b+c+d)/4 + base)

/-- Each clipped table allows an arbitrary common price shift r. The
single cost E includes the rounding and the final sum. -/
def Split (F : TableLaw) (h E : ℝ) : Prop :=
  ∀ ⦃a b c d : ℝ⦄, |a-b| ≤ h → |c-d| ≤ h →
    ∀ (z : ℝ), z = center a b c d → |z| ≤ h →
    ∀ (x : ℝ),
      (∀ r : ℝ, F (min a (b+z)+r) (b+r) (min c (d+z)+r) (d+r) (x+r)) →
      (∀ r : ℝ, F (a+r) (min b (a-z)+r) (c+r) (min d (c-z)+r) (x+r)) →
      F a b c d (x+E)

theorem iterate (mono : PriceMono F) (init : Initial F h base) (step : Split F h E)
    (t : ℕ) {a b c d : ℝ} (hab : |a-b| ≤ h) (hcd : |c-d| ≤ h) :
    F a b c d (score ((1/4)/2^t) a b c d + base + t*E) := by
  induction t generalizing a b c d with
  | zero =>
    rw [pow_zero, div_one, score_initial, Nat.cast_zero, zero_mul, add_zero]
    exact init hab hcd
  | succ t ih =>
    rw [pow_succ, div_mul_eq_div_div, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    apply step hab hcd (center a b c d) rfl (center_abs hab hcd)
    · intro r
      obtain ⟨ha,hc⟩ := left_valid hab hcd r
      exact mono (by linarith only [left_score ((1/4)/2^t) a b c d r]) (ih ha hc)
    · intro r
      obtain ⟨ha,hc⟩ := right_valid hab hcd r
      exact mono (by linarith only [right_score ((1/4)/2^t) a b c d r]) (ih ha hc)


/-- Filling the off-diagonal prices by moving the last coordinate directly
gives the exact residual h/(2 * 2^t). -/
theorem midpoint_exact (mono : PriceMono F) (init : Initial F h base) (step : Split F h E)
    (hh : 0 ≤ h) (t : ℕ) (a d : ℝ) :
    F a (a+h) (d+h) d ((a+d)/2 + base + t*E + h/(2*2^t)) := by
  have ha : |a-(a+h)| ≤ h := by rw [abs_le]; constructor <;> linarith
  have hd : |d+h-d| ≤ h := by rw [abs_le]; constructor <;> linarith
  have hi := iterate mono init step t ha hd
  convert hi using 1
  unfold score
  ring

theorem midpoint (mono : PriceMono F) (init : Initial F h base) (step : Split F h E)
    (hh : 0 ≤ h) (t : ℕ) (a d : ℝ) :
    F a (a+h) (d+h) d ((a+d)/2 + base + t*E + 2*h/2^t) := by
  apply mono _ (midpoint_exact mono init step hh t a d)
  rw [div_mul_eq_div_div]
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) _


/-- Trimming the two prices by direct movement at cost h. -/
theorem trim_abs (a b : ℝ) (hh : 0 ≤ h) :
    |min a (b+h) - min b (a+h)| ≤ h := by
  have ha : min a (b+h)-h ≤ min b (a+h) :=
    le_min (by linarith [min_le_right a (b+h)]) (by linarith [min_le_left a (b+h)])
  have hb : min b (a+h)-h ≤ min a (b+h) :=
    le_min (by linarith [min_le_right b (a+h)]) (by linarith [min_le_left b (a+h)])
  rw [abs_le]
  constructor <;> linarith

/-- For one moving coordinate, each term can use a half wire of its own
size and a half wire of the common size. -/
theorem one_leg {a b p m r : ℝ}
    (hp : p-r ≤ min a (b+h) - min b (a+h) + E)
    (hm : m-r ≤ -(min a (b+h) - min b (a+h)) + E) :
    max (min b (a+h) + (p+r)/2) (min a (b+h) + (m+r)/2) ≤
      (a+b)/2 + r + E/2 := by
  apply max_le <;> linarith [min_le_left a (b+h), min_le_left b (a+h)]

theorem left_branch (a b : ℝ) {p r z : ℝ} (he : 0 ≤ E) (hp : p-r ≤ z+E) :
    min (a+r) (b+p) ≤ min a (b+z) + (r+E) ∧ b+r ≤ b+(r+E) := by
  have ha : min (a+r) (b+p) - (r+E) ≤ min a (b+z) :=
    le_min (by linarith [min_le_left (a+r) (b+p)]) (by linarith [min_le_right (a+r) (b+p)])
  constructor <;> linarith

theorem right_branch (a b : ℝ) {m r z : ℝ} (he : 0 ≤ E) (hm : m-r ≤ -z+E) :
    a+r ≤ a+(r+E) ∧ min (b+r) (a+m) ≤ min b (a-z) + (r+E) := by
  have ha : min (b+r) (a+m) - (r+E) ≤ min b (a-z) :=
    le_min (by linarith [min_le_left (b+r) (a+m)]) (by linarith [min_le_right (b+r) (a+m)])
  constructor <;> linarith

/-- Rounding in logarithmic units fits in one width, including zero distance. -/
theorem rounding {d W : ℝ} (hd : 0 ≤ d) (hdw : d ≤ W) :
    0 ≤ d * Real.log 2 ∧ d * Real.log 2 ≤ W := by
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact ⟨mul_nonneg hd (Real.log_nonneg (by norm_num)), (mul_le_of_le_one_right hd h₂).trans hdw⟩


/-- Cancellation of the common wire and addition of the two terms. -/
theorem one_leg_width {a b d W p m q r : ℝ} (hd : 0 ≤ d) (hdw : d ≤ W)
    (hp : d * (p-r) ≤ min a (b+d*q) - min b (a+d*q) + d * Real.log 2)
    (hm : d * (m-r) ≤ -(min a (b+d*q) - min b (a+d*q)) + d * Real.log 2) :
    max (min b (a+d*q) + (d/2)*p + (d/2)*r)
        (min a (b+d*q) + (d/2)*m + (d/2)*r) + W * Real.log 2 - d*r ≤
      (a+b)/2 + 3*W := by
  have hw := hd.trans hdw
  have h₁ := (rounding hd hdw).2
  have h₂ := (rounding hw le_rfl).2
  have ha := min_le_left a (b+d*q)
  have hb := min_le_left b (a+d*q)
  rw [sub_le_iff_le_add, ← le_sub_iff_add_le, max_le_iff]
  constructor <;> linarith

theorem split_width {d W : ℝ} (hd : 0 ≤ d) (hdw : d ≤ W) (x r : ℝ) :
    max (x+(r+d*Real.log 2)) (x+(r+d*Real.log 2)) + W*Real.log 2 - r ≤ x + 3*W := by
  rw [max_self]
  have hw := hd.trans hdw
  linarith [(rounding hd hdw).2, (rounding hw le_rfl).2]

/-- One inductive cost for the last moving leg. Here L can be the
logarithm of an upper bound for one copy of its alphabet. -/
theorem midpoint_width {W L : ℝ} (mono : PriceMono F)
    (init : Initial F h (base+3*W)) (step : Split F h (3*W))
    (hh : 0 ≤ h) (t : ℕ) (hh' : h ≤ W * (2^t * L)) (a d : ℝ) :
    F a (a+h) (d+h) d ((a+d)/2 + base + (3*W*(1+t)+2*W*L)) := by
  have h₀ : 2*h/2^t ≤ 2*W*L := by
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^t)]
    linarith
  apply mono _ (midpoint mono init step hh t a d)
  linarith

end Singmaster.Monomial

