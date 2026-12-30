module

public import Pascal.Taylor.Basic
public import Pascal.Taylor.Shift

/-!
# Choosing the shift length

With F the amplitude of the main term, take H to be the integer part
of Y divided by the (2T)-th root of F. A common reserve controls the
endpoint, approximation and dual losses.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Finset Real

variable {T j l : ℕ} {Y P a b : ℝ}

theorem Scale.select (h : Scale T P)
    (hy : P ^ (1/(5:ℝ)) ≤ Y) (hy' : Y ≤ P) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (hjT : 1000*j ≤ T) (hlT : 1000*l ≤ T)
    (ha : P ^ (1/(T:ℝ)) ≤ |a|) (ha' : |a| ≤ P ^ ((T:ℝ)/100))
    (hb : |b| ≤ |a| * P ^ (-1/(T:ℝ))) :
    ∃ H : ℕ, ∃ B : ℝ, Setup T j l H Y a b B (reserve T P ^ T) ∧
      (H:ℝ) ≤ P ∧ 8 * P^(sigma T) ≤ B ∧ 160 * P^(sigma T) ≤ reserve T P ^ T := by
  let R := reserve T P
  let Q := R^T
  let B := |a| ^ (1/(2*(T:ℝ)))
  let H := ⌊Y/B⌋₊
  have hp := h.p
  have ht := h.large
  have ht' := h.t
  have hr : 1 ≤ R := h.base
  have hq : 1 ≤ Q := one_le_pow₀ hr
  have hr' : 160 ≤ R := h.constant
  have hR : 0 < R := by linarith
  have hQ : 0 < Q := by linarith
  have hy₀ : R^(20*T^2) ≤ Y := h.bottom.le.trans hy
  have hy₁ : 0 < Y := lt_of_lt_of_le (by positivity) hy₀
  have hmaj : Q^100 ≤ |a| := h.major.le.trans ha
  have hf₀ : 0 < |a| := lt_of_lt_of_le (by positivity) hmaj
  have hb₀ : 0 < B := by unfold B; positivity
  have he : B^(2*T) = |a| := by
    unfold B
    rw [← Real.rpow_mul_natCast hf₀.le]
    push_cast
    rw [one_div_mul_cancel (by positivity),Real.rpow_one]
  have hb₁ : R^2 ≤ B := by
    apply (pow_le_pow_iff_left₀ (by positivity) hb₀.le (show 2*T ≠ 0 by omega)).mp
    rw [he,← pow_mul]
    exact (pow_le_pow_right₀ hr (show 2*(2*T) ≤ T*100 by omega)).trans
      ((pow_mul R T 100).le.trans hmaj)
  have hb₂ : B ≤ R^(T^2) := by
    apply (pow_le_pow_iff_left₀ hb₀.le (by positivity) (show 2*T ≠ 0 by omega)).mp
    rw [he,← pow_mul]
    exact (ha'.trans h.top.ge).trans (pow_le_pow_right₀ hr (by
      rw [show T^3 = T^2*T by ring]
      gcongr; omega))
  have hb₃ : 2 ≤ B :=
    (show 2 ≤ R by linarith).trans ((le_self_pow₀ hr (by decide : 2 ≠ 0)).trans hb₁)
  have ht₂ : T ≤ T^2 := Nat.le_self_pow (by decide) _
  have hy₂ : 2*B ≤ Y := by
    refine (mul_le_mul (show 2 ≤ R by linarith) hb₂ hb₀.le hR.le).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hr (by omega)).trans hy₀
  have hH : 1 ≤ H := Nat.le_floor (by
    rw [Nat.cast_one,le_div_iff₀ hb₀]
    linarith)
  have hu : (H:ℝ)*B ≤ Y :=
    (le_div_iff₀ hb₀).mp (Nat.floor_le (by positivity))
  have hd : Y ≤ 2*H*B := by
    rw [← div_le_iff₀ hb₀]
    have hHp : (1:ℝ) ≤ H := by exact_mod_cast hH
    have hl' : Y/B < H+1 := Nat.lt_floor_add_one _
    linarith
  have hminor : |b| * Q^100 ≤ |a| := by
    apply (le_div_iff₀ (by positivity)).mp
    rw [show Q^100 = _ from h.major, div_eq_mul_inv, ← Real.rpow_neg h.p.le,
      ← neg_div]
    exact hb
  have hfreq : |a| * Q^2 ≤ Y^T := by
    calc
      _ ≤ R^(T^3)*(R^T)^2 := mul_le_mul_of_nonneg_right (ha'.trans h.top.ge)
        (by positivity)
      _ = R^(T^3+T*2) := by rw [pow_add,pow_mul R T]
      _ ≤ (R^(20*T^2))^T := by
        rw [← pow_mul]
        apply pow_le_pow_right₀ hr
        have ht₃ : T^2 ≤ T^3 := Nat.pow_le_pow_right (by omega) (by omega)
        rw [show 20*T^2*T = 20*T^3 by ring]
        omega
      _ ≤ Y^T := pow_le_pow_left₀ (by positivity) hy₀ T
  have hsmall : 160 * P^(sigma T) ≤ R^2 := by
    rw [sq]
    exact mul_le_mul hr' h.target (by positivity) hR.le
  refine ⟨H,B,⟨by omega,hj,hl,by omega,by omega,h.weak.trans ?_,?_,hb₃,he,
    hmaj,hminor,hfreq,hd,hu⟩,?_,?_,?_⟩
  · exact le_self_pow₀ hr (by omega)
  · exact (pow_le_pow_right₀ hr (show T ≤ 20*T^2 by omega)).trans hy₀
  · exact (le_mul_of_one_le_right (Nat.cast_nonneg H) (by linarith : 1 ≤ B)).trans
      (hu.trans hy')
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 160)
      (by positivity)).trans (hsmall.trans hb₁)
  · exact hsmall.trans (pow_le_pow_right₀ hr (by omega))

end Singmaster.Taylor
