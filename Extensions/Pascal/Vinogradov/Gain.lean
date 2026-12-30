module

public import Pascal.Vinogradov.Basic

/-!
# A gradual gain per block

The selected block can have repeated residues, so its gain is chosen
to be at most 1/k. In the other case shifted power sums supply the
larger gain (K-D)/k at a current gain D.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

open Real

variable {k : ℕ}

def gain (k t : ℕ) : ℝ :=
  K k * (1 - (1 - 1/(k:ℝ)^3)^t)

theorem K_le_square (k : ℕ) : K k ≤ k*k := by
  have h : k ≤ k*k := by simpa [sq] using (Nat.le_self_pow (by decide : 2 ≠ 0) k)
  rw [K, Nat.mul_succ]
  omega

theorem K_le_real (k : ℕ) : (K k : ℝ) ≤ (k:ℝ)^2 := by
  rw [sq]
  exact_mod_cast K_le_square k

theorem base_range (hk : 1 ≤ k) : 0 ≤ 1 - 1/(k:ℝ)^3 ∧ 1 - 1/(k:ℝ)^3 ≤ 1 := by
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ h) (by positivity)),
    sub_le_self _ (by positivity)⟩

theorem gain_bounds (hk : 1 ≤ k) (t : ℕ) : 0 ≤ gain k t ∧ gain k t ≤ K k := by
  obtain ⟨h₀,h₁⟩ := base_range hk
  unfold gain
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (pow_le_one₀ h₀ h₁)),
    mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (pow_nonneg h₀ _))⟩


theorem gain_step (hk : 1 ≤ k) (t : ℕ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ gain k (t+1) = gain k t + δ ∧
      (k:ℝ)*δ ≤ 1 ∧ gain k t + (k:ℝ)*δ ≤ K k := by
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := lt_of_lt_of_le zero_lt_one h
  have hb := gain_bounds hk t
  let z := (K k : ℝ) - gain k t
  have hz : 0 ≤ z := sub_nonneg.mpr hb.2
  have h₁ : z ≤ (k:ℝ)^2 := (sub_le_self _ hb.1).trans (K_le_real k)
  have he : (k:ℝ)*(z/(k:ℝ)^3) = z/(k:ℝ)^2 := by field_simp
  refine ⟨z/(k:ℝ)^3, by positivity, ?_, he.trans_le ((div_le_one (by positivity)).mpr h₁), ?_⟩
  · unfold z gain
    rw [pow_succ]
    ring
  rw [he]
  have h₂ : z/(k:ℝ)^2 ≤ z := div_le_self hz (one_le_pow₀ h)
  exact (add_le_add le_rfl h₂).trans_eq (by unfold z; ring)

private theorem half (hk : 1 ≤ k) :
    (1 - 1/(k:ℝ)^3)^(k^3) ≤ 1/2 := by
  have h₁ : (1:ℝ) ≤ (k^3:ℕ) := by exact_mod_cast Nat.one_le_pow 3 k hk
  have he := Real.one_sub_div_pow_le_exp_neg h₁
  rw [Nat.cast_pow, Real.exp_neg] at he
  apply he.trans
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])


theorem gain_final (hk : 100 ≤ k) : (K k:ℝ) - 1/(k:ℝ)^4 ≤ gain k (k^5) := by
  have hk' : 1 ≤ k := by omega
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk'
  have h₂ : (k:ℝ)^6 ≤ 2^(k^2) := by
    have hl : k^6 ≤ k^k := Nat.pow_le_pow_right hk' (by omega)
    have hu : k^k ≤ (2^k)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    rw [← Nat.pow_mul, ← sq] at hu
    exact_mod_cast hl.trans hu
  have hi : (1 - 1/(k:ℝ)^3)^(k^5) ≤ 1/(k:ℝ)^6 := by
    rw [show k^5 = k^3*k^2 by ring, pow_mul]
    apply (pow_le_pow_left₀ (pow_nonneg (base_range hk').1 _) (half hk') _).trans
    rw [one_div, inv_pow, one_div]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h₂
  have h₃ := mul_le_mul (K_le_real k) hi (pow_nonneg (base_range hk').1 _) (sq_nonneg _)
  rw [show (k:ℝ)^2 * (1/(k:ℝ)^6) = 1/(k:ℝ)^4 by field_simp] at h₃
  unfold gain
  linarith only [h₃]

end Singmaster.Vinogradov
