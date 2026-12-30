module

public import Pascal.Numeric.API

/-!
# The finite Fejér kernel

The normalized square of a geometric sum gives a partition of unity on a
uniform grid. Its values decay quadratically away from the integers.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Fejer

open Finset Real

def series (k : ℕ) (x : ℝ) : ℂ :=
  ∑ s ∈ range k, eC (s * x)

def kernel (k : ℕ) (x : ℝ) : ℝ :=
  ‖series k x‖ ^ 2 / (k : ℝ)^2

theorem kernel_nonneg (k : ℕ) (x : ℝ) : 0 ≤ kernel k x := by
  unfold kernel
  positivity

theorem char_zero : eC 0 = 1 := by simp [eC]

theorem char_mul_nat (s : ℕ) (x : ℝ) : eC (s*x) = eC x ^ s := by
  induction s with
  | zero => simp [char_zero]
  | succ s ih => rw [Nat.cast_succ, add_mul, one_mul, eC_add, ih, pow_succ]

theorem char_fract (x : ℝ) : eC (Int.fract x) = eC x :=
  eC_sub_intCast x ⌊x⌋

theorem char_exp (x : ℝ) :
    eC x = Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) := by
  unfold eC
  push_cast
  congr 1
  ring

theorem chord_upper (x : ℝ) : ‖eC x - 1‖ ≤ 8 * |x| := by
  rw [char_exp]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg x)

theorem chord_lower {x δ : ℝ} (hd : 0 ≤ δ) (hl : δ ≤ |x|) (hu : |x| ≤ 1 - δ) :
    4 * δ ≤ ‖eC x - 1‖ := by
  rw [char_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * x / 2 = π * x by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : |sin (π * x)| = |sin (π * |x|)| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, mul_neg, sin_neg, abs_neg]
  rw [hs]
  have hsin : 2 * δ ≤ sin (π * |x|) := by
    by_cases h : |x| ≤ 1 / 2
    · have ha := Real.le_sin_mul (show 0 ≤ 2 * |x| by positivity) (by linarith)
      rw [show π / 2 * (2 * |x|) = π * |x| by ring] at ha
      linarith
    · have ha := Real.le_sin_mul (show 0 ≤ 2 * (1 - |x|) by linarith) (by linarith)
      rw [show π / 2 * (2 * (1 - |x|)) = π - π * |x| by ring, Real.sin_pi_sub] at ha
      linarith
  linarith [le_abs_self (sin (π * |x|))]

theorem expand (k : ℕ) (x : ℝ) :
    (kernel k x : ℂ) =
      (∑ i ∈ range k, ∑ j ∈ range k, eC (((i:ℝ)-j)*x)) / (k:ℂ)^2 := by
  rw [kernel, Complex.sq_norm, Complex.ofReal_div, ← Complex.mul_conj]
  push_cast
  unfold series
  rw [map_sum, sum_mul]
  simp_rw [mul_sum, sub_mul, eC_sub]

theorem series_mul (k : ℕ) (x : ℝ) :
    series k x * (eC x - 1) = eC (k * x) - 1 := by
  simp only [series, char_mul_nat, geom_sum_mul]

theorem series_zero {k : ℕ} {u : ℤ} (hu : u ≠ 0) (hu' : |(u : ℝ)| < k) :
    series k (u / (k : ℝ)) = 0 := by
  have hk : (0:ℝ) < k := (abs_nonneg _).trans_lt hu'
  have hpos : 0 < |(u : ℝ) / k| := abs_pos.mpr (div_ne_zero (by exact_mod_cast hu) hk.ne')
  have hlt : |(u : ℝ) / k| < 1 := by
    rw [abs_div, abs_of_pos hk, div_lt_one hk]
    exact hu'
  let δ := min |(u : ℝ) / k| (1 - |(u : ℝ) / k|)
  have hd : 0 < δ := lt_min hpos (sub_pos.mpr hlt)
  have hn := chord_lower (x := (u : ℝ) / k) (δ := δ) hd.le (min_le_left _ _)
    (by linarith [show δ ≤ 1 - |(u : ℝ) / k| from min_le_right _ _])
  have h := series_mul k (u / (k : ℝ))
  rw [mul_div_cancel₀ _ hk.ne', eC_intCast, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (norm_pos_iff.mp (by linarith))

private theorem sum_slice {k i j : ℕ} (hi : i ∈ range k) (hj : j ∈ range k) (x : ℝ) :
    ∑ r ∈ range k, eC (((i:ℝ)-j)*(x-r/k)) = if i = j then (k:ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    simp [char_zero]
  rw [ite_eq_right h]
  have hne : (j:ℤ) - i ≠ 0 := by omega
  have hlt : |(((j:ℤ) - i : ℤ) : ℝ)| < k := by
    have hi' : (i:ℝ) < k := by exact_mod_cast mem_range.mp hi
    have hj' : (j:ℝ) < k := by exact_mod_cast mem_range.mp hj
    push_cast
    exact abs_lt.mpr ⟨by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)],
      by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]⟩
  calc
    _ = eC (((i:ℝ)-j)*x) * series k (((j:ℤ) - i : ℤ) / (k : ℝ)) := by
      rw [series, mul_sum]
      apply sum_congr rfl
      intro r _
      rw [← eC_add]
      push_cast
      congr 1
      ring
    _ = 0 := by rw [series_zero hne hlt, mul_zero]

theorem partition {k : ℕ} (hk : 0 < k) (x : ℝ) :
    ∑ r ∈ range k, kernel k (x-r/k) = 1 := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [expand, div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  suffices hs : (∑ i ∈ range k, ∑ r ∈ range k, ∑ j ∈ range k,
      eC (((i:ℝ)-j)*(x-r/k))) = (k:ℂ)^2 by
    simp only [div_eq_mul_inv] at hs
    rw [hs, mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk.ne'))]
  calc
    _ = ∑ _i ∈ range k, (k:ℂ) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      trans ∑ j ∈ range k, if i = j then (k:ℂ) else 0
      · exact sum_congr rfl fun j hj => sum_slice hi hj x
      · rw [sum_ite_eq, ite_eq_left hi]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, sq]

theorem far {k : ℕ} {x δ : ℝ} (hd : 0 < δ)
    (hl : δ ≤ |x|) (hu : |x| ≤ 1 - δ) :
    kernel k x ≤ (1 / δ)^2 / (k:ℝ)^2 := by
  have h := chord_lower hd.le hl hu
  have hs : ‖series k x‖ ≤ 1 / δ := by
    rw [le_div_iff₀ hd]
    have hb : ‖series k x‖ * (4 * δ) ≤ 2 := by
      apply (mul_le_mul_of_nonneg_left h (norm_nonneg (series k x))).trans
      rw [← norm_mul, series_mul]
      apply (norm_sub_le _ _).trans
      rw [norm_eC, norm_one]
      norm_num
    linarith
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs _) (sq_nonneg _)

/-- Up to half a grid step the geometric sum retains at least half
its maximum norm. -/
theorem near {k : ℕ} (hk : 0 < k) {x δ : ℝ} (hs : 2 * (k:ℝ) * δ ≤ 1)
    (hx : |x| ≤ δ) : 1 ≤ 4 * kernel k x := by
  have hb : (k:ℝ) ≤ 2 * ‖series k x‖ := by
    by_cases h : x = 0
    · subst x
      simp [series, char_zero]
      linarith [show (0:ℝ) ≤ k from Nat.cast_nonneg _]
    have h₁ : (k:ℝ) * |x| ≤ k * δ := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)
    have h₂ : |(k:ℝ) * x| ≤ 1 - |(k:ℝ) * x| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      linarith
    have hc := chord_lower (abs_nonneg _) le_rfl h₂
    rw [← series_mul, norm_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hc
    have he := hc.trans (mul_le_mul_of_nonneg_left (chord_upper x) (norm_nonneg _))
    exact le_of_mul_le_mul_right (by linarith : (k:ℝ) * |x| ≤ 2 * ‖series k x‖ * |x|)
      (abs_pos.mpr h)
  rw [kernel, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg k) hb 2]

end Singmaster.Numeric.Fejer
