module

public import Pascal.Numeric.FourierKernel

/-!
# Weighted averages of the finite kernel

A uniform error for mixed exponential averages gives the same error for
a translated kernel. The square of the grid size in the normalization
cancels the number of terms in the expansion.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Fejer

open Finset Real

variable {P : ℝ}

theorem avg_const (hw : 0 < weight P) (x : ℂ) :
    avg P (fun _ => x) = x := by
  have hn : (weight P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  rw [avg, ← sum_mul, ← Complex.ofReal_sum, ← weight, mul_div_cancel_left₀ _ hn]

theorem avg_add (P : ℝ) (f g : ℕ → ℂ) :
    avg P (fun n => f n + g n) = avg P f + avg P g := by
  simp only [avg, mul_add, sum_add_distrib, add_div]

theorem avg_sub (P : ℝ) (f g : ℕ → ℂ) :
    avg P (fun n => f n - g n) = avg P f - avg P g := by
  simp only [avg, mul_sub, sum_sub_distrib, sub_div]

theorem avg_left (P : ℝ) (c : ℂ) (f : ℕ → ℂ) :
    avg P (fun n => c * f n) = c * avg P f := by
  simp only [avg, ← mul_div_assoc, mul_sum, mul_left_comm c]

theorem avg_sum {ι : Type} (P : ℝ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    avg P (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, avg P (f i) := by
  simp only [avg, div_eq_mul_inv, mul_sum, ← sum_mul]
  rw [sum_comm]

theorem avg_norm_le {f : ℕ → ℂ} {g : ℕ → ℝ}
    (h : ∀ n ∈ primes P, ‖f n‖ ≤ g n) :
    ‖avg P f‖ ≤ ‖avg P (fun n => (g n : ℂ))‖ := by
  rw [avg, avg, norm_div, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  apply sum_le_sum
  intro n hn
  have hp : n.Prime := (mem_filter.mp hn).2
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hp.one_le)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left (h n hn) hl

def moment (P : ℝ) (k : ℕ) (Z W : ℕ → ℝ) (x : ℝ) : ℂ :=
  avg P (fun n => (kernel k (Z n - x) : ℂ) * eC (-W n))

def pair (P : ℝ) (Z W : ℕ → ℝ) (i j : ℕ) : ℂ :=
  avg P (fun n => eC (((i:ℝ) - j) * Z n - W n))

def spectrum (k : ℕ) (x : ℝ) (A : ℕ → ℕ → ℂ) : ℂ :=
  (∑ i ∈ range k, ∑ j ∈ range k, eC (-(((i:ℝ)-j)*x)) * A i j) / (k:ℂ)^2

theorem moment_eq (P : ℝ) (k : ℕ) (Z W : ℕ → ℝ) (x : ℝ) :
    moment P k Z W x = spectrum k x (pair P Z W) := by
  have ht (n : ℕ) :
      (kernel k (Z n - x) : ℂ) * eC (-W n) =
      ((k:ℂ)^2)⁻¹ * ∑ i ∈ range k, ∑ j ∈ range k,
        eC (-(((i:ℝ)-j)*x)) * eC (((i:ℝ) - j)*Z n - W n) := by
    rw [expand, div_eq_mul_inv, mul_comm _ ((k:ℂ)^2)⁻¹, mul_assoc]
    congr 1
    simp_rw [sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← eC_add, ← eC_add]
    congr 1
    ring
  unfold moment spectrum pair
  simp_rw [ht, avg_left, avg_sum, avg_left, div_eq_mul_inv]
  rw [mul_comm]

theorem spectrum_error {k : ℕ} (hk : 0 < k) (x : ℝ)
    {A B : ℕ → ℕ → ℂ} {δ : ℝ}
    (h : ∀ i ∈ range k, ∀ j ∈ range k, ‖A i j - B i j‖ ≤ δ) :
    ‖spectrum k x A - spectrum k x B‖ ≤ δ := by
  simp only [spectrum, ← sub_div, ← sum_sub_distrib, ← mul_sub, norm_div, norm_pow,
    Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range k, ∑ _j ∈ range k, δ := by
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j hj
      rw [norm_mul, norm_eC, one_mul]
      exact h i hi j hj
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

def line (u i j : ℕ) : ℂ := if i = j + u then 1 else 0

theorem spectrum_line (k u : ℕ) (x : ℝ) :
    spectrum k x (line u) = ((k-u : ℕ) : ℂ) * eC (-(u*x)) / (k:ℂ)^2 := by
  have hf : (range k).filter (fun j => j + u ∈ range k) = range (k-u) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [spectrum, sum_comm]
  congr 1
  calc
    _ = ∑ j ∈ range k, if j+u ∈ range k then eC (-(u*x)) else 0 := by
      apply sum_congr rfl
      intro j _
      simp only [line, mul_ite, mul_one, mul_zero, sum_ite_eq', Nat.cast_add,
        add_sub_cancel_left]
    _ = _ := by rw [← sum_filter, hf, sum_const, card_range, nsmul_eq_mul]

variable {Z W : ℕ → ℝ} {T k : ℕ}

theorem moment_line (hw : 0 < weight P) (hu : Uniform T P Z)
    (hk : 0 < k) (hf : k < freq T) {u : ℕ} (hu' : u ≤ 1) (x : ℝ) :
    ‖moment P k Z (fun n => u * Z n) x - spectrum k x (line u)‖ ≤ eps T := by
  rw [moment_eq]
  apply spectrum_error hk
  intro i hi j hj
  rw [mem_range] at hi hj
  unfold line pair
  by_cases h : i = j + u
  · subst i
    rw [ite_eq_left rfl]
    simp only [Nat.cast_add, add_sub_cancel_left, sub_self, char_zero, avg_const hw, norm_zero]
    unfold eps
    positivity
  · rw [ite_eq_right h, sub_zero]
    have he (n : ℕ) : ((i:ℝ)-j)*Z n - u*Z n = (((i:ℤ)-j-u : ℤ):ℝ) * Z n := by
      push_cast
      ring
    simp_rw [he]
    exact hu ((i:ℤ)-j-u) (by omega) (by omega)

theorem moment_cross (hk : 0 < k) (hf : k < freq T)
    (hc : ∀ h : ℤ, h.natAbs < freq T → Cross T P Z W h) (x : ℝ) :
    ‖moment P k Z W x‖ ≤ eps T := by
  rw [moment_eq]
  have he : spectrum k x (fun _ _ => 0) = 0 := by simp [spectrum]
  rw [← sub_zero (spectrum _ _ _), ← he]
  apply spectrum_error hk
  intro i hi j hj
  rw [mem_range] at hi hj
  rw [sub_zero]
  simpa only [pair, Cross, Int.cast_sub, Int.cast_natCast] using hc ((i:ℤ)-j) (by omega)

theorem avg_kernel (hw : 0 < weight P) (hu : Uniform T P Z)
    (hk : 0 < k) (hf : k < freq T) :
    ‖avg P (fun n => (kernel k (Z n) : ℂ))‖ ≤ eps T + 1 / (k:ℝ) := by
  have h := moment_line hw hu hk hf (u := 0) (by decide) 0
  simp only [moment, Nat.cast_zero, zero_mul, neg_zero, char_zero, mul_one, sub_zero,
    spectrum_line, Nat.sub_zero] at h
  have hb := (norm_sub_norm_le _ _).trans h
  have he : (k:ℝ) / k^2 = 1/k := by field_simp
  rw [norm_div, norm_pow, Complex.norm_natCast, he] at hb
  exact sub_le_iff_le_add.mp hb

theorem moment_main (hw : 0 < weight P) (hu : Uniform T P Z)
    (hk : 0 < k) (hf : k < freq T) (x : ℝ) :
    ‖moment P k Z Z x - (((k:ℂ) - 1) * eC (-x) / (k:ℂ)^2)‖ ≤ eps T := by
  simpa only [spectrum_line, Nat.cast_one, one_mul, Nat.cast_sub (show 1 ≤ k by omega)]
    using moment_line hw hu hk hf (u := 1) (by decide) x

end Singmaster.Numeric.Fejer
