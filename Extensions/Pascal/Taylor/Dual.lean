module

public import Pascal.Taylor.Jensen

/-!
# One useful coordinate of the dual box

The complete sum in each coordinate is geometric. A pair of rows with
well separated coefficients saves a factor Q in a single coordinate.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Singmaster.Vinogradov Finset Real

variable {k s H : ℕ} {S : Finset ℕ} {γ : ℕ → ℂ}

def kernel (s H : ℕ) {k : ℕ} (α β : Fin k → ℝ) :=
  ∑ y ∈ box k s H, character α y * (starRingEnd ℂ) (character β y)

theorem kernel_factor (s H : ℕ) (α β : Fin k → ℝ) :
    kernel s H α β =
      ∏ i, Fejer.series (length s H (i.val+1)) (α i - β i) := by
  unfold kernel box Fejer.series
  rw [prod_univ_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [character,← eC_sub, ← sum_sub_distrib, ← mul_sub]
  rw [eC_sum]

theorem kernel_trivial (s H : ℕ) (α β : Fin k → ℝ) :
    ‖kernel s H α β‖ ≤ (box k s H).card := by
  apply (norm_sum_le _ _).trans
  simp [character,norm_eC]

theorem series_gain {x Q : ℝ} {m : ℕ} (hu : |x| ≤ 1/2)
    (hq : 0 < Q) (hl : Q ≤ m * |x|) :
    ‖Fejer.series m x‖ ≤ (m:ℝ) / Q := by
  have hm : 0 < (m:ℝ) := pos_of_mul_pos_left (hq.trans_le hl) (abs_nonneg _)
  have h := Fejer.chord_lower (x := x) (abs_nonneg x) le_rfl (by linarith)
  have hc := norm_sub_le (eC (m*x)) 1
  rw [← Fejer.series_mul, norm_mul, norm_eC, norm_one] at hc
  rw [le_div_iff₀ hq]
  calc
    _ ≤ ‖Fejer.series m x‖ * ((m:ℝ) * |x|) := by gcongr
    _ = ‖Fejer.series m x‖ * (4*|x|) * ((m:ℝ)/4) := by ring
    _ ≤ (1+1) * ((m:ℝ)/4) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans hc) (by positivity)
    _ ≤ _ := by linarith

theorem kernel_gain {Q : ℝ} (s H : ℕ) (α β : Fin k → ℝ) (i : Fin k)
    (hq : 0 < Q) (hu : |α i - β i| ≤ 1/2)
    (hl : Q ≤ (H:ℝ)^(i.val+1) * |α i - β i|) :
    ‖kernel s H α β‖ ≤ ((box k s H).card : ℝ) / Q := by
  let L (j : Fin k) := length s H (j.val+1)
  have hl' : Q ≤ (L i : ℝ) * |α i - β i| := by
    apply hl.trans
    gcongr
    exact_mod_cast Nat.le_mul_of_pos_left (H^(i.val+1)) (Nat.succ_pos s)
  rw [kernel_factor,norm_prod]
  calc
    _ ≤ ∏ j : Fin k, (L j : ℝ) * (if j = i then 1/Q else 1) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      by_cases he : j = i
      · subst j
        rw [ite_eq_left rfl, ← div_eq_mul_one_div]
        exact series_gain hu hq hl'
      rw [ite_eq_right he,mul_one]
      apply (norm_sum_le _ _).trans
      simp [norm_eC,L]
    _ = _ := by
      rw [prod_mul_distrib, ← Nat.cast_prod, prod_ite_eq' _ i]
      rw [ite_eq_left (mem_univ _), ← div_eq_mul_one_div]
      simp only [box_card,L,length_prod]

theorem dual_eq (S : Finset ℕ) (α : ℕ → Fin k → ℝ) (γ : ℕ → ℂ) (s H : ℕ) :
    ((∑ y ∈ box k s H, ‖dual S α γ y‖^2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, γ n * (starRingEnd ℂ) (γ m) * kernel s H (α n) (α m) := by
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj]
  unfold dual
  simp only [map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  unfold kernel
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by rw [map_mul,mul_mul_mul_comm]

theorem dual_le (S : Finset ℕ) (α : ℕ → Fin k → ℝ) (hγ : ∀ n, ‖γ n‖ = 1)
    (s H : ℕ) :
    (∑ y ∈ box k s H, ‖dual S α γ y‖^2) ≤
      ∑ n ∈ S, ∑ m ∈ S, ‖kernel s H (α n) (α m)‖ := by
  have he := congrArg norm (dual_eq S α γ s H)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  refine (norm_sum_le _ _).trans ?_
  simp [hγ]

end Singmaster.Taylor
