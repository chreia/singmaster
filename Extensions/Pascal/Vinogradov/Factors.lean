module

public import Pascal.Vinogradov.Transfer

/-!
# Accumulated constants for the induction
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

variable {k s t : ℕ}

def stepFactor (k s : ℕ) := (2:ℝ)^(1+6*k^2+4*s)

def coefficient (k t : ℕ) := (2:ℝ)^(100*(t+1)^2*k^4)

theorem coefficient_pos (k t : ℕ) : 0 < coefficient k t := by
  unfold coefficient
  positivity

theorem stepFactor_pos (k s : ℕ) : 0 < stepFactor k s := by
  unfold stepFactor
  positivity

theorem coefficient_step (hk : 1 ≤ k) (t : ℕ) :
    stepFactor k (t*k)*coefficient k t + stepFactor k (t*k)*coefficient k t ≤
      coefficient k (t+1) := by
  rw [← two_mul, stepFactor, coefficient, coefficient, ← pow_add, ← pow_succ']
  apply pow_le_pow_right₀ (by norm_num)
  have hk₁ : 1 ≤ k^4 := Nat.one_le_pow _ _ hk
  have hk₂ : k^2 ≤ k^4 := Nat.pow_le_pow_right hk (by decide)
  have htk : t*k ≤ t*k^4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 1 + 6*k^4 + 4*(t*k^4) + 100*(t+1)^2*k^4 + 1 := by omega
    _ ≤ 100*(t+1)^2*k^4 + 300*k^4 + 200*t*k^4 := by rw [Nat.mul_assoc 200]; omega
    _ = _ := by ring

theorem coefficient_final (hk : 100 ≤ k) :
    coefficient k (k^5) ≤ (2:ℝ)^(1000*k^15) := by
  have h : 1 ≤ k^5 := Nat.one_le_pow _ _ (by omega)
  unfold coefficient
  apply pow_le_pow_right₀ (by norm_num)
  calc
    _ ≤ 100 * (2*k^5)^2 * k^4 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = 400*k^14 := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))


theorem distinct_factor (k s : ℕ) :
    2*(k:ℝ)^k * (2^k)^k * (4:ℝ)^(2*s) ≤ stepFactor k s := by
  have hk : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  calc
    _ ≤ 2*(2^k:ℝ)^k * (2^k)^k * (4:ℝ)^(2*s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk _) (by positivity))
        (by positivity)) (by positivity)
    _ = (2:ℝ)^(1+2*k^2+4*s) := by
      rw [show (4:ℝ)=2^2 by norm_num, ← pow_mul, ← pow_mul 2 2, ← pow_succ', ← pow_add,
        ← pow_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem repeated_factor (k s : ℕ) :
    2*((k:ℝ)*k*2^k)^2 ≤ stepFactor k s := by
  have hk : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  calc
    _ ≤ 2*(2^k*2^k*2^k:ℝ)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hk) (by positivity)) _)
        (by positivity)
    _ = (2:ℝ)^((k+k+k)*2+1) := by rw [pow_succ' (2:ℝ) ((k+k+k)*2), pow_mul, pow_add, pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by have := Nat.le_self_pow (by decide : 2 ≠ 0) k; omega)

end Singmaster.Vinogradov
