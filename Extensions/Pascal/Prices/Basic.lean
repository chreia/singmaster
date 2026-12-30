module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Logarithmic and metric estimates for the position test
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real

theorem half_le_log_two : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem log_two_le_one : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

def word (n B : ℕ) : ℕ := 2^(100*(n*B))

theorem word_pos (n B : ℕ) : 0 < word n B := by
  unfold word
  positivity

theorem log_word (n B : ℕ) :
    50*((n:ℝ)*B) ≤ log (word n B) ∧ log (word n B) ≤ 100*((n:ℝ)*B) := by
  simp only [word, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_mul]
  have hp : 0 ≤ (n:ℝ)*B := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_right half_le_log_two hp]
  · linarith only [mul_le_mul_of_nonneg_right log_two_le_one hp]

theorem log_word_sq (n B : ℕ) :
    log ((word n B:ℝ)^2) ≤ 200*((n:ℝ)*B) := by
  rw [log_pow, Nat.cast_ofNat]
  linarith only [(log_word n B).2]

variable {τ G : ℝ}

theorem hypotenuse_le (hG : 0 < G) (τ : ℝ) :
    sqrt (G^2+τ^2) ≤ G + τ^2/(2*G) := by
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  have h : 2*G * (τ^2/(2*G)) = τ^2 :=
    mul_div_cancel₀ _ (by positivity)
  linarith only [h, sq_nonneg (τ^2/(2*G))]

theorem hypotenuse_one_le (τ : ℝ) : sqrt (1+τ^2) ≤ 1 + τ^2/2 := by
  simpa using hypotenuse_le (by norm_num : (0:ℝ) < 1) τ

theorem hypotenuse_two_ge (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    2 + τ^2/5 ≤ sqrt (4+τ^2) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  have h : τ^2 ≤ 5 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg τ)]

theorem tour_le (G : ℝ) (ht : 0 ≤ τ) :
    1 + (1+G) + τ + G + 1 + sqrt (1+τ^2) ≤ 2*((2+G)+τ) := by
  have h : sqrt (1+τ^2) ≤ 1+τ := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by linarith⟩
  linarith only [h]

theorem triangle_ge (G : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    (2+G) + τ^2/10 ≤ (sqrt (4+τ^2) + sqrt (G^2+τ^2) + (2+G)) / 2 := by
  have h : G ≤ sqrt (G^2+τ^2) :=
    le_trans (le_abs_self G) <| by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg τ])
  linarith only [h, hypotenuse_two_ge ht ht']

end Singmaster.Prices
