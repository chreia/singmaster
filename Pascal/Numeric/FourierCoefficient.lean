module

public import Pascal.Numeric.FourierApprox
public import Pascal.Numeric.FourierAverage

/-!
# The first Fourier coefficient of the interpolant

Summation by parts on the grid gives the coefficient as a geometric
factor. Bounding the chord at one grid step keeps it away from zero.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Fejer

open Finset Real

def sample (k : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ r ∈ range k, ((r:ℂ)/k) * f (r / (k:ℝ))

def slope (k : ℕ) : ℂ := sample k (fun x => eC (-x))

def first (k : ℕ) : ℂ := (k-1:ℂ) * slope k / (k:ℂ)^2

variable {k : ℕ}

theorem slope_mul (hk : 1 < k) : slope k * (eC (-1/k) - 1) = 1 := by
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  have hk₁ : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x : ℝ := -1/k
  let f (i : ℕ) := ((i:ℂ)/k) * eC (i*x)
  have step (i : ℕ) :
      f (i+1) - f i = ((i:ℂ)/k * eC (-(i/(k:ℝ)))) * (eC x - 1) +
        eC x / k * eC (i*x) := by
    unfold f
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, eC_add,
      show -(i / (k:ℝ)) = i*x by unfold x; ring]
    ring
  have hs : series k x = 0 := by
    simpa only [Int.cast_neg, Int.cast_one] using
      (series_zero (k := k) (u := -1) (by decide) (by simpa using hk'))
  have he : f k = 1 := by
    have hz : eC (-1) = 1 := by simpa only [Int.cast_neg, Int.cast_one] using eC_intCast (-1)
    rw [show f k = ((k:ℂ)/k) * eC (k*(-1/(k:ℝ))) from rfl,
      mul_div_cancel₀ _ hk₀.ne', hz, div_self hk₁, one_mul]
  have h := sum_range_sub f k
  simp_rw [step, sum_add_distrib, ← sum_mul, ← mul_sum] at h
  change slope k * (eC x - 1) + eC x / k * series k x = f k - f 0 at h
  rw [hs, he, show f 0 = 0 by simp [f], mul_zero, add_zero, sub_zero] at h
  exact h

theorem first_lower (hk : 9 ≤ k) : 1/9 ≤ ‖first k‖ := by
  have hk' : (9:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  have hs : (k:ℝ) ≤ 8 * ‖slope k‖ := by
    have h := mul_le_mul_of_nonneg_left (chord_upper (-1/k)) (norm_nonneg (slope k))
    rw [← norm_mul, slope_mul (by omega), norm_one, abs_div, abs_neg, abs_one,
      abs_of_pos hk₀] at h
    field_simp at h
    linarith
  have hc : ‖(k:ℂ) - 1‖ = (k:ℝ) - 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [first, norm_div, norm_mul, hc, norm_pow, Complex.norm_natCast, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ k - 1 by linarith)]

theorem sample_main (k : ℕ) :
    sample k (fun x => (k-1:ℂ) * eC (-x) / (k:ℂ)^2) = first k := by
  unfold first slope sample
  rw [div_eq_mul_inv ((k-1:ℂ) * _), mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem sample_error {f g : ℝ → ℂ} {δ : ℝ} (k : ℕ) (h : ∀ x, ‖f x - g x‖ ≤ δ) :
    ‖sample k f - sample k g‖ ≤ k * δ := by
  simp only [sample, ← sum_sub_distrib, ← mul_sub]
  apply (norm_sum_le _ _).trans
  rw [show (k:ℝ) * δ = (range k).card • δ by rw [card_range, nsmul_eq_mul]]
  apply sum_le_card_nsmul
  intro i hi
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact (mul_le_of_le_one_left (norm_nonneg _) (grid_mem hi).2).trans (h _)

theorem sample_moment (P : ℝ) (k : ℕ) (Z W : ℕ → ℝ) :
    sample k (moment P k Z W) =
      avg P (fun n => (smear k (Z n) : ℂ) * eC (-W n)) := by
  simp only [smear, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, sum_mul, mul_assoc]
  simp_rw [avg_sum, avg_left]
  rfl

variable {Z W : ℕ → ℝ} {P : ℝ} {T l : ℕ}

theorem test_error (hw : 0 < weight P) (hu : Uniform T P Z)
    (hl : 0 < l) (hf : l < freq T) {δ : ℝ} (hd : 0 < δ) {f : ℕ → ℝ}
    (h : ∀ n ∈ primes P, |Int.fract (Z n) - f n| ≤ 2 * δ + 4 * kernel l (Z n)) :
    ‖test P Z W - avg P (fun n => (f n : ℂ) * eC (-W n))‖ ≤
      2 * δ + 4 * (eps T + 1 / (l:ℝ)) := by
  rw [test, ← avg_sub]
  apply (avg_norm_le (g := fun n => 2 * δ + 4 * kernel l (Z n)) ?_).trans
  · simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      avg_add, avg_const hw, avg_left]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hd.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (avg_kernel hw hu hl hf) (by norm_num))
  · intro n hn
    rw [← sub_mul, norm_mul, norm_eC, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact h n hn

theorem smear_error (hw : 0 < weight P) (hu : Uniform T P Z) (W : ℕ → ℝ)
    (hk : 0 < k) (hl : 0 < l) (hf : l < freq T) {δ : ℝ} (hd : 0 < δ)
    (hs : 2 * (l:ℝ) * δ ≤ 1) (hm : (k:ℝ) * ((1/δ)^2 / (k:ℝ)^2) ≤ δ) :
    ‖test P Z W - sample k (moment P k Z W)‖ ≤ 2 * δ + 4 * (eps T + 1 / (l:ℝ)) := by
  rw [sample_moment]
  exact test_error hw hu hl hf hd fun _ _ => approximate hk hl hd hs hm _

theorem diagonal (hw : 0 < weight P) (hu : Uniform T P Z)
    (hk : 0 < k) (hf : k < freq T) :
    ‖sample k (moment P k Z Z) - first k‖ ≤ k * eps T := by
  rw [← sample_main]
  exact sample_error _ (moment_main hw hu hk hf)

theorem mixed (hk : 0 < k) (hf : k < freq T)
    (hc : ∀ h : ℤ, h.natAbs < freq T → Cross T P Z W h) :
    ‖sample k (moment P k Z W)‖ ≤ k * eps T := by
  have h := sample_error (f := moment P k Z W) (g := fun _ => 0) (δ := eps T) k
    (fun x => by rw [sub_zero]; exact moment_cross hk hf hc x)
  simpa only [show sample k (fun _ => 0) = 0 by simp [sample], sub_zero] using h

end Singmaster.Numeric.Fejer
