module

public import Pascal.Vinogradov.Gain

/-!
# Transfer of the power gain across the two scales
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

open Real

variable {k t : ℕ} {N p M : ℝ}

theorem gain_transfer (hk : 1 ≤ k) (hN : 0 < N) (hp : 1 ≤ p) (hM : 0 ≤ M)
    (hu : N ≤ p^k) (hl : N ≤ M*p) :
    N^gain k (t+1) ≤ N^gain k t * p^2 ∧
    N^gain k (t+1) ≤ M^gain k t * p^K k := by
  have hp' := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨δ,hδ,he,h₁,h₂⟩ := gain_step hk t
  have hg := (gain_bounds hk t).1
  rw [he, Real.rpow_add hN]
  have h : N^δ ≤ p^((k:ℝ)*δ) := by
    rw [Real.rpow_natCast_mul hp'.le]
    exact Real.rpow_le_rpow hN.le hu hδ
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply h.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num; linarith)
  apply (mul_le_mul (Real.rpow_le_rpow hN.le hl hg) h (by positivity) (by positivity)).trans
  rw [Real.mul_rpow hM hp'.le, mul_assoc, ← Real.rpow_add hp', ← Real.rpow_natCast p]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp h₂) (by positivity)

theorem shorten_interval {N p : ℕ} (hp : 0 < p) (hp' : p ≤ N) :
    (N:ℝ) ≤ ((N/p+2:ℕ):ℝ)*p ∧ ((N/p+2:ℕ):ℝ)*p ≤ 4*(N:ℝ) := by
  have h : N ≤ (N/p+2)*p := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ N hp).le.trans (Nat.mul_le_mul_left p (Nat.le_succ _))
  have h' : (N/p+2)*p ≤ 4*N := by
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self N p
    omega
  exact ⟨by exact_mod_cast h, by exact_mod_cast h'⟩

end Singmaster.Vinogradov
