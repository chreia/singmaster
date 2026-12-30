module

public import Pascal.Numeric.FourierCoefficient

/-!
# The two finite Fourier estimates

The short kernel bounds the proportion of samples close to an integer.
The long kernel approximates the fractional part in mean absolute error.
Both means use the prime logarithm weights.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Fejer

open Finset Real

def mean (P : ℝ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ primes P, log (n:ℝ) * f n) / weight P

open scoped Classical in
def jump (δ x : ℝ) : ℝ :=
  if ∃ m : ℤ, |x - m| ≤ δ then 1 else 0

variable {T k l : ℕ} {P : ℝ} {Z : ℕ → ℝ}

structure ShortGrid (T l : ℕ) : Prop where
  pos : 0 < l
  below : l < freq T
  gap : 2 * (l:ℝ) * eta T ≤ 1
  mass : eps T + 1 / (l:ℝ) ≤ 4 * eta T

theorem short_grid (ht : 1000000 ≤ T) : ShortGrid T (T^3/2) := by
  have ht₀ : 1 < T := by omega
  have ht₁ : (1:ℝ) < T := by exact_mod_cast ht₀
  have ht₂ : (0:ℝ) < T := by linarith
  have ht₃ : 1000000 ≤ T^3 :=
    ht.trans (by simpa using pow_le_pow_right₀ ht₀.le (show 1 ≤ (3:ℕ) by decide))
  let l := T^3 / 2
  have hl : 0 < l := by unfold l; omega
  refine ⟨hl, (Nat.div_le_self _ _).trans_lt
    (pow_lt_pow_right₀ ht₀ (by decide : 3 < (12:ℕ))), ?_, ?_⟩
  · have h : 2 * (l:ℝ) ≤ (T:ℝ)^3 := by exact_mod_cast Nat.mul_div_le (T^3) 2
    unfold eta
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    exact h
  · have hl' : 1 / (l:ℝ) ≤ 3 * eta T := by
      have hp : T^3 ≤ 3*l := by unfold l; omega
      unfold eta
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hp
    have he : eps T ≤ eta T :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ ht₁.le (by decide : 3 ≤ (50:ℕ)))
    change eps T + 1 / (l:ℝ) ≤ _
    linarith

theorem long_grid (ht : 0 < T) (hk : T^9 ≤ k) :
    (k:ℝ) * ((1/eta T)^2 / (k:ℝ)^2) ≤ eta T := by
  have hp : 0 < k := lt_of_lt_of_le (by positivity) hk
  unfold eta
  field_simp
  exact_mod_cast hk

theorem cast_mean (P : ℝ) (f : ℕ → ℝ) :
    (mean P f : ℂ) = avg P (fun n => (f n : ℂ)) := by
  simp only [mean, avg, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul]

theorem mean_le (hw : 0 < weight P) (hu : Uniform T P Z) (hl : ShortGrid T l)
    {a : ℝ} {f : ℕ → ℝ} (h : ∀ n, f n ≤ a + 4 * kernel l (Z n)) :
    mean P f ≤ a + 16 * eta T := by
  have hg : mean P (fun n => kernel l (Z n)) ≤ 4 * eta T := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs, ← Complex.norm_real, cast_mean]
    exact (avg_kernel hw hu hl.pos hl.below).trans hl.mass
  calc
    mean P f ≤ mean P (fun n => a + 4 * kernel l (Z n)) := by
      apply div_le_div_of_nonneg_right _ hw.le
      apply sum_le_sum
      intro n hn
      have hp : n.Prime := (mem_filter.mp hn).2
      exact mul_le_mul_of_nonneg_left (h n)
        (log_nonneg (by exact_mod_cast hp.one_le))
    _ = a + 4 * mean P (fun n => kernel l (Z n)) := by
      apply Complex.ofReal_inj.mp
      simp only [cast_mean, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        avg_add, avg_const hw, avg_left]
    _ ≤ _ := by linarith

/-- A sample within η of an integer carries a fixed amount of kernel mass. -/
theorem jump_mass (hw : 0 < weight P) (hu : Uniform T P Z) (hl : ShortGrid T l) :
    mean P (fun n => jump (eta T) (Z n)) ≤ 16 * eta T := by
  classical
  rw [← zero_add (16 * eta T)]
  apply mean_le hw hu hl
  intro n
  rw [jump, zero_add]
  split
  · next h =>
      obtain ⟨m,hm⟩ := h
      rw [← kernel_periodic (eC_sub_intCast (Z n) m)]
      exact near hl.pos hl.gap hm
  · exact mul_nonneg (by norm_num) (kernel_nonneg _ _)

/-- The probability and mean absolute error bounds for the original frequency grid. -/
theorem finite_test (s : Scale T P) (hw : 0 < weight P) (hu : Uniform T P Z) :
    mean P (fun n => jump (eta T) (Z n)) ≤ 20 * eta T ∧
    mean P (fun n => |Int.fract (Z n) - smear (freq T) (Z n)|) ≤ 22 * eta T := by
  have ht : 1000000 ≤ T := s.large
  have ht₀ : 0 < T := by omega
  have hd : 0 < eta T := by unfold eta; positivity
  have hl := short_grid ht
  have hk : 0 < freq T := hl.pos.trans hl.below
  have hm := long_grid ht₀ (show T^9 ≤ freq T from
    pow_le_pow_right₀ ht₀ (by decide : (9:ℕ) ≤ 12))
  constructor
  · exact (jump_mass hw hu hl).trans (by linarith)
  · apply le_trans (mean_le hw hu hl (a := 2 * eta T) _)
    · linarith
    · intro n
      exact approximate hk hl.pos hd hl.gap hm (Z n)

end Singmaster.Numeric.Fejer
