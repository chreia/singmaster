module

public import Pascal.Numeric.CarryPhase

/-!
# Testing a sum of factorial digits

All higher powers have a small total contribution. A first digit well
above the reference has a small whole sum. Two nearby numerators have
nearly equal sums, and the reference sum itself has large norm.
-/

@[expose] public section
noncomputable section
namespace Singmaster.Numeric.Carry

open Finset Real

variable {T C X j : ℕ} {P : ℝ} {u : Fin 6 → ℕ}
  (w : Window T P C X u) (s : Scale T P) (pc : PrimeCancel T P) (f : Fourier T P)

def error (T C : ℕ) : ℝ := (J C : ℝ) * (1000 * eta T)

theorem eta_nonneg (T : ℕ) : 0 ≤ eta T := by unfold eta; positivity

theorem unit_le_error (T C : ℕ) : 1000 * eta T ≤ error T C :=
  le_mul_of_one_le_left (mul_nonneg (by norm_num) (eta_nonneg T))
    (by exact_mod_cast (show 1 ≤ J C by unfold J; omega))

include w s

private theorem error_small : 20 * error T C < 1/10 := by
  have ht : (1000000:ℝ) ≤ T := by exact_mod_cast s.large
  have h₁ : 0 < (T:ℝ) := by linarith only [ht]
  have h₂ : (J C:ℝ) ≤ T := by exact_mod_cast (show J C ≤ T from by
    have := index_le w (j := J C) le_rfl
    omega)
  have h₃ : (1000000:ℝ)^2 ≤ (T:ℝ)^2 := pow_le_pow_left₀ (by norm_num) ht 2
  unfold error eta
  field_simp
  nlinarith only [h₂, mul_le_mul_of_nonneg_left h₃ h₁.le, h₁]

include pc f

theorem higher_bound (i k : Fin 6) (hj : 2 ≤ j) (hJ : j ≤ J C) :
    ‖test P (digit (u i) j) (digit (u k) 1)‖ ≤ 1000 * eta T := by
  rcases w.size i j (by omega) hJ with he|he
  · exact (test_tiny _ (positive s) (he.trans w.tiny)).trans
      (le_mul_of_one_le_left (eta_nonneg _) (by norm_num))
  · exact f.off (digit_uniform w s pc i (by omega) hJ he) (cross_higher w s pc i k hj hJ)

theorem series_error (i k : Fin 6) :
    ‖series P (J C) (digit (u k) 1) (u i) - test P (digit (u i) 1) (digit (u k) 1)‖ ≤
      error T C := by
  rw [series, sum_eq_sum_Ico_succ_bot (by unfold J; omega), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Ico 2 (J C+1), 1000 * eta T := sum_le_sum fun j hj =>
      higher_bound w s pc f i k (mem_Ico.mp hj).1 (Nat.le_of_lt_succ (mem_Ico.mp hj).2)
    _ ≤ error T C := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, error]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (eta_nonneg _))
      exact_mod_cast (show J C + 1 - 2 ≤ J C by omega)

theorem series_large (k : Fin 6) :
    10 * error T C < ‖series P (J C) (digit (u k) 1) (u k)‖ := by
  have h₁ := f.main (first_uniform w s pc k)
  have h₂ := series_error w s pc f k k
  have h₃ := abs_norm_sub_norm_le (series P (J C) (digit (u k) 1) (u k))
    (test P (digit (u k) 1) (digit (u k) 1))
  have h₄ := (neg_le_abs _).trans h₃
  have hn : 0 ≤ error T C := (mul_nonneg (by norm_num) (eta_nonneg _)).trans (unit_le_error T C)
  linarith only [h₁,h₂,h₄,hn,error_small w s]

theorem series_far (i k : Fin 6) (h : Far T P (u i) (u k)) :
    ‖series P (J C) (digit (u k) 1) (u i)‖ ≤ 2 * error T C := by
  have h₁ := f.off (first_uniform w s pc i) (cross_first w s pc i k h)
  have h₂ := series_error w s pc f i k
  have h₃ := norm_sub_norm_le (series P (J C) (digit (u k) 1) (u i))
    (test P (digit (u i) 1) (digit (u k) 1))
  linarith only [h₁,h₂,h₃,unit_le_error T C]

theorem series_close (i l k : Fin 6) (h : |(u i:ℝ)-u l|/P ≤ 1/D T P) :
    ‖series P (J C) (digit (u k) 1) (u i) - series P (J C) (digit (u k) 1) (u l)‖ ≤
      3 * error T C := by
  have h₁ := f.close (W := digit (u k) 1) (Z' := digit (u l) 1)
    (first_uniform w s pc i) (by
      intro p hp
      rw [digit, digit, pow_one, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg p : 0 ≤ (p:ℝ))]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (positive s) (band_lt hp).le).trans
        (h.trans w.tiny))
  let S := series P (J C) (digit (u k) 1)
  let Z := fun i => test P (digit (u i) 1) (digit (u k) 1)
  have h₂ := series_error w s pc f i k
  have h₃ := series_error w s pc f l k
  have h₄ := norm_sub_le (S (u i) - Z i + (Z i - Z l)) (S (u l) - Z l)
  have h₅ := norm_add_le (S (u i) - Z i) (Z i - Z l)
  rw [show S (u i) - Z i + (Z i - Z l) - (S (u l) - Z l) = S (u i) - S (u l) by ring] at h₄
  unfold S Z at h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅,unit_le_error T C]

end Singmaster.Numeric.Carry
