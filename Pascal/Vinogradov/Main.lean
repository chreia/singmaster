module

public import Pascal.Vinogradov.Recurrence

/-!
# An explicit high-moment bound

The difference from the expected saving in the exponent is at most k⁻⁴
at moment k⁶, with an elementary constant uniform in k.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Real

theorem mean_value {k N : ℕ} (hk : 100 ≤ k) (hN : 0 < N) :
    (J k (k^6) N : ℝ) ≤ (2:ℝ)^(1000*k^15) *
      (N:ℝ)^(2*(k:ℝ)^6 - K k + 1/(k:ℝ)^4) := by
  have h := recurrence hk (k^5) N hN
  rw [statement, show k^5*k=k^6 by ring] at h
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : (0:ℝ) < N := zero_lt_one.trans_le h₁
  apply ((le_div_iff₀ (by positivity : 0 < (N:ℝ)^gain k (k^5))).mpr h).trans
  rw [mul_div_assoc, ← Real.rpow_natCast (N:ℝ) (2*k^6), ← Real.rpow_sub h₂]
  apply mul_le_mul (coefficient_final hk) _ (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le h₁
  push_cast
  linarith only [gain_final hk]

end Singmaster.Vinogradov
