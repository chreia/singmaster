module

public import Pascal.Taylor.Histogram
public import Mathlib.Analysis.MeanInequalities

/-!
# Jensen and Cauchy for the short polynomials

Unit coefficients align all the short sums after raising them to the s-th
power. Cauchy then separates the energy of the moment histogram from the
dual box of frequencies.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Singmaster.Vinogradov Finset Real

def dual {k : ℕ} (S : Finset ℕ) (α : ℕ → Fin k → ℝ) (γ : ℕ → ℂ) (y : Fin k → ℕ) :=
  ∑ n ∈ S, γ n * character (α n) y

variable {k s H : ℕ}

theorem align (z : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ w*z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ hz⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr hz)]

theorem weighted_cauchy {ι : Type*} (S : Finset ι) (f : ι → ℕ) (g : ι → ℂ) :
    ‖∑ i ∈ S, (f i : ℂ) * g i‖ ^ 2 ≤
      ((∑ i ∈ S, (f i)^2 : ℕ) : ℝ) * ∑ i ∈ S, ‖g i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  push_cast
  simp only [norm_mul,Complex.norm_natCast]
  exact sum_mul_sq_le_sq_mul_sq S _ _

theorem power_bound (S : Finset ℕ) (α : ℕ → Fin k → ℝ) (hH : 0 < H) (s : ℕ) :
    ∃ γ : ℕ → ℂ, (∀ n, ‖γ n‖ = 1) ∧
      (∑ n ∈ S, ‖short H (α n)‖^s)^2 ≤
        (J k s H : ℝ) * ∑ y ∈ box k s H, ‖dual S α γ y‖^2 := by
  choose γ hγ hγ' using fun n => align (short H (α n) ^ s)
  have he : ∑ y ∈ box k s H, (hist s H y : ℂ) * dual S α γ y =
      ((∑ n ∈ S, ‖short H (α n)‖^s : ℝ) : ℂ) := by
    simp only [dual,mul_sum]
    rw [sum_comm, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    simp_rw [mul_left_comm _ (γ n), ← mul_sum, ← short_pow hH, hγ', norm_pow]
  refine ⟨γ,hγ,?_⟩
  have hc := weighted_cauchy (box k s H) (hist s H) (dual S α γ)
  rw [sum_hist_sq _ _ hH, he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hc
  exact hc

theorem jensen (S : Finset ℕ) (f : ℕ → ℝ) (hs : 1 ≤ s) (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, f i)^s ≤ (S.card:ℝ)^(s-1) * ∑ i ∈ S, (f i)^s := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S
    (show (1:ℝ) ≤ (s:ℝ) by exact_mod_cast hs) hf
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hs] at h
  simpa only [Real.rpow_natCast] using h

theorem moment_bound (S : Finset ℕ) (α : ℕ → Fin k → ℝ) (hH : 0 < H) (hs : 1 ≤ s) :
    ∃ γ : ℕ → ℂ, (∀ n, ‖γ n‖ = 1) ∧
      (∑ n ∈ S, ‖short H (α n)‖)^(2*s) ≤ (S.card:ℝ)^(2*(s-1)) *
        ((J k s H : ℝ) * ∑ y ∈ box k s H, ‖dual S α γ y‖^2) := by
  obtain ⟨γ,hγ,hc⟩ := power_bound S α hH s
  refine ⟨γ,hγ,?_⟩
  rw [Nat.mul_comm 2 s, pow_mul, Nat.mul_comm 2, pow_mul]
  have hj := jensen S (fun n => ‖short H (α n)‖) hs (fun _ _ => norm_nonneg _)
  apply (pow_le_pow_left₀ (by positivity) hj 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end Singmaster.Taylor
