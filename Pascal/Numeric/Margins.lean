module

public import Pascal.Numeric.Prime
public import Pascal.Numeric.Spacing

/-!
# Size of the logarithmic window
-/

@[expose] public section
noncomputable section

namespace Singmaster.Numeric

open Real

variable {T C X : ℕ} {P : ℝ}

theorem lower_index_log (ht : 1000000 ≤ T) (hx : 2^(T^21) ≤ X) :
    100*(T:ℝ)^20 ≤ log X := by
  have hx' : (2:ℝ)^(T^21) ≤ (X:ℝ) := by exact_mod_cast hx
  have ht₁ : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  apply le_trans _ (log_le_log (by positivity) hx')
  rw [log_pow,Nat.cast_pow]
  have h : (200:ℝ) ≤ (T:ℝ)^1 :=
    (show (200:ℝ) ≤ T by linarith [base_large ht]).trans (le_self_pow₀ ht₁ (by decide))
  rw [show 21 = 20+1 by decide,pow_add]
  calc
    _ = ((T:ℝ)^20 * 200) * (1/2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) log_two_min
      (by norm_num) (by positivity)

theorem scale_chosen (ht : 1000000 ≤ T) (hx : 2^(T^21) ≤ X) (hp : 1 < P)
    (hl : log X ≤ 100*log P) : Scale T P :=
  scale ht hp (by linarith only [lower_index_log ht hx, hl])

theorem Scale.freq_power (s : Scale T P) : 2*(freq T:ℝ) ≤ P^(1/(T:ℝ)) := by
  have ht := s.large
  have ht' := base_large ht
  have ht₀ : 0 < (T:ℝ) := by linarith
  have ht₁ : 1 ≤ (T:ℝ) := by linarith
  apply le_trans _ (s.powers.le.trans _)
  · rw [freq, Nat.cast_pow]
    calc
      _ ≤ (T:ℝ) * T^12 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (T:ℝ)^13 := by ring
      _ ≤ (T:ℝ)^(10*T) := pow_le_pow_right₀ ht₁ (by omega)
      _ ≤ _ := pow_le_pow_left₀ ht₀.le (by linarith) _
  · apply rpow_le_rpow_of_exponent_le s.pos.le
    apply one_div_le_one_div_of_le ht₀
    have h : (T:ℝ) ≤ (T:ℝ)^3 := le_self_pow₀ ht₁ (by decide)
    linarith

theorem Scale.margin (s : Scale T P) : (freq T:ℝ)*P^(4/(T:ℝ)) ≤ D T P := by
  have ht : 0 < (T:ℝ) := by linarith [base_large s.large]
  have hp : 0 < P := zero_lt_one.trans s.pos
  have h : (freq T:ℝ) ≤ P^(1/(T:ℝ)) := by
    linarith only [s.freq_power, Nat.cast_nonneg (α := ℝ) (freq T)]
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ P^(4/(T:ℝ)))).trans
  rw [← Real.rpow_add hp, D, ← add_div]
  exact rpow_le_rpow_of_exponent_le s.pos.le
    (div_le_div_of_nonneg_right (by norm_num) ht.le)

theorem Scale.d_large (s : Scale T P) : 1 < D T P := by
  have h : 0 < (T:ℝ) := by linarith [base_large s.large]
  exact one_lt_rpow s.pos (by positivity)

theorem Scale.tiny (s : Scale T P) : 1 / D T P ≤ eta T := by
  have ht : 1 ≤ (T:ℝ) := by linarith [base_large s.large]
  have h₁ : (T:ℝ)^3 ≤ (freq T:ℝ) := by
    rw [freq, Nat.cast_pow]
    exact pow_le_pow_right₀ ht (by decide)
  have h₂ : 1 ≤ P^(4/(T:ℝ)) := one_le_rpow s.pos.le (by positivity)
  exact one_div_le_one_div_of_le (by positivity) (h₁.trans
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) h₂).trans s.margin))

theorem Scale.first (s : Scale T P) (h : P^50 ≤ (X:ℝ)) : D T P ≤ (X:ℝ)/P := by
  have ht := base_large s.large
  have ht₀ : 0 < (T:ℝ) := by linarith
  have hp := zero_lt_one.trans s.pos
  have he : 50/(T:ℝ) ≤ 1 := (div_le_one ht₀).mpr (by linarith)
  apply (rpow_le_self_of_one_le s.pos.le he).trans
  rw [le_div_iff₀ hp, ← sq]
  exact (pow_le_pow_right₀ s.pos.le (show 2 ≤ 50 by decide)).trans h

theorem Scale.limit (s : Scale T P) (ht : T = 1000000*C) (hc : 1 ≤ C) (hx : 1 < X)
    (hl : log X ≤ 100*log P) : 2*(freq T:ℝ)*(X:ℝ)^C ≤ P^((T:ℝ)/1000) := by
  have ht' := base_large s.large
  have h₀ : 0 < (T:ℝ) := by linarith
  have hp := zero_lt_one.trans s.pos
  have hx₀ : 0 < (X:ℝ) := by positivity
  have h₁ : 2*(freq T:ℝ) ≤ P :=
    s.freq_power.trans (rpow_le_self_of_one_le s.pos.le ((div_le_one h₀).mpr (by linarith)))
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (X:ℝ)^C)).trans
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hp.ne' (by positivity), log_pow, log_rpow hp,ht]
  push_cast
  have hc₁ : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg C), log_pos s.pos,
    mul_le_mul_of_nonneg_right hc₁ (log_pos s.pos).le]

theorem Scale.tail (s : Scale T P) (hx : 1 < X)
    (hl : log X ≤ 100*log P) : (X:ℝ)^C < P^(J C) := by
  have hp := zero_lt_one.trans s.pos
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow,J]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg C),log_pos s.pos]

end Singmaster.Numeric
