module

public import Pascal.Numeric.Margins

/-!
# Simultaneous separation of six numerators at every large lower index
-/

@[expose] public section
noncomputable section

namespace Singmaster.Numeric
open Real

theorem window_exists_poly {C X : ℕ} (hc : 0 < C) (hx : 2^((1000000*C)^21) ≤ X)
    {u : Fin 6 → ℕ} (hu : ∀ i, X ≤ u i) (hv : ∀ i, u i ≤ X^C) :
    ∃ P : ℝ, Scale (1000000*C) P ∧ Window (1000000*C) P C X u := by
  let T := 1000000*C
  have ht : 1000000 ≤ T := by unfold T; omega
  have hx' : 2^(T^21) ≤ X := hx
  have hx₁ : 1 < X := lt_of_lt_of_le
    (Nat.one_lt_pow (by positivity) (by decide)) hx
  have hx₂ : 1 < (X:ℝ) := by exact_mod_cast hx₁
  have hc₀ : 0 < (C:ℝ) := Nat.cast_pos.mpr hc
  let z := log (X:ℝ) / (450000*C)
  have hz : 0 < z := div_pos (log_pos hx₂) (by positivity)
  have hz' : log (X:ℝ) = 450000*C*z := (mul_div_cancel₀ _ (by positivity)).symm
  obtain ⟨i,hi,h⟩ := Selector.choose hz hc u
  obtain ⟨w,hlo,hhi⟩ := Selector.chosen_exp (T:=T) rfl hc hx₁ hz' hi h
  let P := exp (i*z)
  have s : Scale T P := scale_chosen ht hx' w.hp hlo
  have hp : 0 < P := exp_pos _
  have hp' : P^50 ≤ (X:ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, Nat.cast_ofNat]
    exact hhi
  refine ⟨P, s, rfl, hc, hx₁, hu, hv, hp', s.tail hx₁ hlo, s.first hp',
    s.limit rfl hc hx₁ hlo, s.tiny, s.margin, s.d_large, w.sizes, w.gaps, w.ratios ?_⟩
  exact fun v => lt_of_lt_of_le (by omega : 0 < X) (hu v)

theorem polynomial_cutoff_le {C : ℕ} (hc : 0 < C) :
    (2:ℕ)^((1000000*C)^21) ≤ 2^(2^(5000000*C)) := by
  apply Nat.pow_le_pow_right (by decide)
  have hc' : 1000000*C ≤ 2^(20+C) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le
  refine (Nat.pow_le_pow_left hc' 21).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem window_exists {C X : ℕ} (hc : 0 < C) (hx : 2^(2^(5000000*C)) ≤ X)
    {u : Fin 6 → ℕ} (hu : ∀ i, X ≤ u i) (hv : ∀ i, u i ≤ X^C) :
    ∃ P : ℝ, Scale (1000000*C) P ∧ Window (1000000*C) P C X u :=
  window_exists_poly hc ((polynomial_cutoff_le hc).trans hx) hu hv

end Singmaster.Numeric
