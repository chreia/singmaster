module

public import Pascal.Numeric.API
public import Pascal.Taylor.Margins

/-!
# A polynomial scale for integer cancellation

All frequencies and interval lengths follow the single-band formulation.
The loss in the exponent here is a fixed power of T.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Finset Real

def IntCancel (T : ℕ) (P : ℝ) : Prop :=
  ∀ {Y a b : ℝ} {j l u v : ℕ},
    P ^ (1/(5:ℝ)) ≤ Y → Y ≤ P → Y/2 ≤ u → (v:ℝ) ≤ 4*Y →
    1 ≤ j → 1 ≤ l → 1000*j ≤ T → 1000*l ≤ T →
    P ^ (1/(T:ℝ)) ≤ |a| → |a| ≤ P ^ ((T:ℝ)/100) →
    |b| ≤ |a| * P ^ (-1/(T:ℝ)) →
    ‖∑ n ∈ Icc u v, eC (phase Y a b j l n)‖ ≤ Y * P ^ (-sigma T)

structure Scale (T : ℕ) (P : ℝ) : Prop where
  large : 1000000 ≤ T
  pos : 1 < P
  logs : (T:ℝ)^20 ≤ log P

def reserve (T : ℕ) (P : ℝ) : ℝ := P ^ (1/(100*(T:ℝ)^2))

namespace Scale

variable {T : ℕ} {P : ℝ} (h : Scale T P)
include h

theorem t : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by have := h.large; omega)
theorem p : 0 < P := zero_lt_one.trans h.pos

theorem base : 1 ≤ reserve T P :=
  Real.one_le_rpow h.pos.le (by positivity)

theorem big : (2:ℝ)^(2000*(4*T)^15) ≤ reserve T P := by
  have ht := h.t
  have hp := h.p
  have hl : 200000*(4:ℝ)^15 ≤ (T:ℝ)^3 := by
    have h₁ : 1000000 ≤ (T:ℝ) := by exact_mod_cast h.large
    exact (show 200000*(4:ℝ)^15 ≤ 1000000^3 by norm_num).trans
      ((pow_le_pow_left₀ (by positivity) h₁ 3).trans
        (pow_le_pow_right₀ (by linarith) (by decide)))
  rw [reserve, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow,Real.log_rpow hp]
  push_cast
  calc
    _ ≤ 2000*(4*(T:ℝ))^15 := mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])
    _ ≤ 1/(100*(T:ℝ)^2) * (T:ℝ)^20 := by
      field_simp
      linarith only [hl]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.logs (by positivity)

theorem power {e : ℕ} (he : e ≤ 2000*(4*T)^15) :
    (2:ℝ)^e ≤ reserve T P :=
  (pow_le_pow_right₀ (by norm_num) he).trans h.big

theorem constant : 160 ≤ reserve T P := by
  have ht := h.large
  have ht' : 1 ≤ (4*T)^15 := Nat.one_le_pow _ _ (by omega)
  exact (show (160:ℝ) ≤ 2^8 by norm_num).trans (h.power (by omega))

theorem weak : 2^(32*T) ≤ reserve T P := by
  have ht := h.large
  have ht' : 4*T ≤ (4*T)^15 := Nat.le_self_pow (by decide) _
  exact h.power (by omega)

theorem cost :
    (P^(sigma T))^(2*(4*T)^6) ≤ reserve T P := by
  have ht := h.t
  have h₁ : 1000000 ≤ (T:ℝ) := by exact_mod_cast h.large
  have h₂ : 200*(4:ℝ)^6 ≤ (T:ℝ)^2 := by
    exact (show 200*(4:ℝ)^6 ≤ 1000000 by norm_num).trans
      (h₁.trans (le_self_pow₀ (by linarith) (by decide)))
  rw [reserve, sigma, ← Real.rpow_mul_natCast h.p.le]
  apply Real.rpow_le_rpow_of_exponent_le h.pos.le
  push_cast
  field_simp
  linarith only [h₂]

theorem target : P^(sigma T) ≤ reserve T P := by
  have ht := h.large
  have hx : 1 ≤ 2*(4*T)^6 :=
    Nat.mul_pos (by decide) (pow_pos (by omega) _)
  exact (le_self_pow₀ (Real.one_le_rpow h.pos.le
    (show 0 ≤ sigma T by unfold sigma; positivity)) (show 2*(4*T)^6 ≠ 0 by omega)).trans h.cost

theorem unit : reserve T P ^ (100*T^2) = P := by
  have ht := h.t
  rw [reserve, ← Real.rpow_mul_natCast h.p.le]
  push_cast
  rw [one_div_mul_cancel (by positivity),Real.rpow_one]

theorem bottom : reserve T P ^ (20*T^2) = P^(1/(5:ℝ)) := by
  have ht := h.t
  rw [reserve, ← Real.rpow_mul_natCast h.p.le]
  congr 1
  push_cast
  field_simp
  ring

theorem top : reserve T P ^ (T^3) = P^((T:ℝ)/100) := by
  have ht := h.t
  rw [reserve, ← Real.rpow_mul_natCast h.p.le]
  congr 1
  push_cast
  field_simp

theorem major : (reserve T P ^ T)^100 = P^(1/(T:ℝ)) := by
  have ht := h.t
  rw [reserve, ← pow_mul, ← Real.rpow_mul_natCast h.p.le]
  congr 1
  push_cast
  field_simp

theorem slack {H : ℕ} (hH : (H:ℝ) ≤ P) :
    (H:ℝ)^(1/(4*(T:ℝ))^4) ≤ reserve T P := by
  have ht := h.t
  refine (Real.rpow_le_rpow (by positivity) hH (by positivity)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le h.pos.le
  have ht' : 1000000 ≤ (T:ℝ) := by exact_mod_cast h.large
  have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000000) ht' 2
  field_simp
  linarith

end Scale

end Singmaster.Taylor
