module

public import Pascal.Vinogradov.Factors

/-!
# Arithmetic bounds for the two terms of one congruencing step
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

variable {k s : ℕ} {p N M X C z u : ℝ}

theorem step_distinct (hp : 0 ≤ p) (hN : 0 ≤ N) (hX : 0 ≤ X) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (h₁ : p^k ≤ 2^k*N) (h₂ : M*p ≤ 4*N)
    (hz : z ≤ u * p^K k) (hx : X*u ≤ C*M^(2*s)) :
    2*p^(2*s) * (N^k * ((k:ℝ)^k * p^(k*k-K k)) * X) * z ≤
      stepFactor k s * C * N^(2*(k+s)) := by
  have h₃ : p^(k*k) ≤ (2^k*N)^k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₁ _
  have h₄ : p^(k*k) = p^(k*k-K k)*p^K k := by
    rw [← pow_add, Nat.sub_add_cancel (K_le_square k)]
  calc
    _ ≤ 2*p^(2*s) * (N^k * ((k:ℝ)^k * p^(k*k-K k)) * X) * (u*p^K k) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ = 2*(k:ℝ)^k*N^k*p^(k*k)*p^(2*s)*(X*u) := by rw [h₄]; ac_rfl
    _ ≤ 2*(k:ℝ)^k*N^k*p^(k*k)*p^(2*s)*(C*M^(2*s)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 2*(k:ℝ)^k*N^k*p^(k*k)*C*(M*p)^(2*s) := by rw [mul_pow]; ring
    _ ≤ 2*(k:ℝ)^k*N^k*(2^k*N)^k*C*(4*N)^(2*s) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₃ (by positivity)) hC)
        (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)
    _ = (2*(k:ℝ)^k * (2^k)^k * (4:ℝ)^(2*s)) * C * N^(2*(k+s)) := by
      rw [mul_pow (2^k:ℝ) N, mul_pow (4:ℝ) N, Nat.mul_add, pow_add,
        Nat.two_mul k, pow_add N k k]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (distinct_factor k s) hC) (by positivity)


theorem step_repeated (hp : 0 < p) (hN : 0 ≤ N) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hz : z ≤ u * p^2) (hx : X*u ≤ C*N^(2*s)) :
    2*((k:ℝ)*k*(2*N)^k/p)^2 * X * z ≤
      stepFactor k s * C * N^(2*(k+s)) := by
  calc
    _ ≤ 2*((k:ℝ)*k*(2*N)^k/p)^2 * X * (u*p^2) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = 2*((k:ℝ)*k*2^k)^2 * (N^k)^2 * (X*u) := by
      rw [mul_pow (2:ℝ) N]
      field_simp
    _ ≤ 2*((k:ℝ)*k*2^k)^2 * (N^k)^2 * (C*N^(2*s)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 2*((k:ℝ)*k*2^k)^2 * C * N^(2*(k+s)) := by
      rw [Nat.mul_add, pow_add N, Nat.mul_comm 2 k, pow_mul N k 2]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (repeated_factor k s) hC) (by positivity)

end Singmaster.Vinogradov
