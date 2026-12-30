module

public import Pascal.Numeric.FourierTest

/-!
# The finite Fourier test for prime averages

The interpolation grid has size T⁹. The extra frequency available below
T¹² allows the first harmonic to be subtracted from every grid frequency.
A kernel of size ⌊T³/2⌋ controls the jump in the fractional part.
-/

@[expose] public section

namespace Singmaster.Numeric

open Fejer

theorem fourier {T : ℕ} {P : ℝ} (s : Scale T P) (hw : 0 < weight P) : Fourier T P := by
  have ht : 1000000 ≤ T := s.large
  have ht₀ : 1 < T := by omega
  have ht₁ : (1:ℝ) < T := by exact_mod_cast ht₀
  have ht₂ : (0:ℝ) < T := by linarith
  have ht₃ : 1000000 ≤ T^3 :=
    ht.trans (by simpa using pow_le_pow_right₀ ht₀.le (show 1 ≤ (3:ℕ) by decide))
  let k := T^9
  let l := T^3 / 2
  have hk₉ : 9 ≤ k := (Nat.lt_pow_self ht₀).le
  have hk : 0 < k := by omega
  have hl : ShortGrid T l := short_grid ht
  have hkf : k < freq T := pow_lt_pow_right₀ ht₀ (by decide : 9 < (12:ℕ))
  have hd : 0 < eta T := by unfold eta; positivity
  have hd' : eta T ≤ 1/1000000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht₃)
  have hm := long_grid (show 0 < T by omega) (show T^9 ≤ k from le_rfl)
  have hmass := hl.mass
  have hke : k * eps T ≤ eta T := by
    unfold k eps eta
    rw [Nat.cast_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← pow_add]
    exact pow_le_pow_right₀ ht₁.le (by decide)
  constructor
  · intro Z hu
    have h₁ := smear_error hw hu Z hk hl.pos hl.below hd hl.gap hm
    have h₂ := diagonal hw hu hk hkf
    have h₃ := first_lower hk₉
    rw [norm_sub_rev] at h₁ h₂
    have h₄ := (norm_sub_norm_le _ _).trans h₁
    have h₅ := (norm_sub_norm_le _ _).trans h₂
    linarith
  · intro Z W hu hc
    have h₁ := smear_error hw hu W hk hl.pos hl.below hd hl.gap hm
    have h₂ := mixed hk hkf hc
    have h₃ := (norm_sub_norm_le _ _).trans h₁
    linarith
  · intro Z Z' W hu hZ
    have h₁ := test_error (W := W) (f := fun n => Int.fract (Z' n)) hw hu hl.pos hl.below hd
      (fun n hn => perturb hl.pos hd hl.gap (hZ n hn))
    exact h₁.trans (by linarith)

end Singmaster.Numeric
