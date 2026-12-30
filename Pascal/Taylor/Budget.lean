module

public import Pascal.Taylor.Choice

/-!
# The budget for the Vinogradov mean value

The dual estimate saves R^T, where R is the common reserve. The constants
in the mean value, its exponent loss and the desired final gain each
consume at most one power of R.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Singmaster.Vinogradov Finset Real

variable {T k H : ℕ} {P Y : ℝ}

theorem exponential_cost (hk : 1 ≤ k) :
    (100:ℝ)^(2*k^6) * ((k:ℝ)^6+1)^k * 2^(1000*k^15) * 2^(2*k^6)
      ≤ 2^(2000*k^15) := by
  have h₁ : (k:ℝ)^6+1 ≤ 2^(k^6) := by exact_mod_cast (Nat.lt_two_pow_self (n := k^6))
  have h₂ : k^6*k ≤ k^15 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hk (by omega)
  have h₃ : k^6 ≤ k^15 := Nat.pow_le_pow_right hk (by omega)
  calc
    _ ≤ ((2:ℝ)^7)^(2*k^6) * (2^(k^6))^k * 2^(1000*k^15) * 2^(2*k^6) := by
      gcongr
      norm_num
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem growth {s : ℕ} {X Q R Z C D : ℝ} (hs : 1 ≤ s) (hY : 0 < Y)
    (hZ : 0 < Z) (hR : 0 < R) (hQ : 0 < Q)
    (hH : 0 < H) (hX : 0 ≤ X)
    (hx : X^(2*s) ≤ 100^(2*s) * Y^(2*s) * ((s:ℝ)+1)^k * D / Q)
    (hd : D ≤ C * (H:ℝ)^(2*s) * R)
    (hc : 100^(2*s) * ((s:ℝ)+1)^k * C * 2^(2*s) ≤ R)
    (hz : Z^(2*s) ≤ R) (hq : R^3 ≤ Q) :
    X ≤ Y*H/(2*Z) := by
  apply (pow_le_pow_iff_left₀ hX (by positivity) (show 2*s ≠ 0 by omega)).mp
  rw [div_pow,mul_pow Y,mul_pow (2:ℝ),le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right hx (by positivity)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hQ]
  calc
    _ ≤ 100^(2*s) * Y^(2*s) * ((s:ℝ)+1)^k * (C*(H:ℝ)^(2*s)*R) *
        (2^(2*s)*Z^(2*s)) := by gcongr
    _ = Y^(2*s)*(H:ℝ)^(2*s) * ((100^(2*s)*((s:ℝ)+1)^k*C*2^(2*s))*R*Z^(2*s)) := by ring
    _ ≤ Y^(2*s)*(H:ℝ)^(2*s)*(R*R*R) := by gcongr
    _ ≤ _ := by rw [show R*R*R = R^3 by ring]; gcongr

theorem Scale.mean_budget (h : Scale T P) (hH : 0 < H) (hH' : (H:ℝ) ≤ P)
    (hvm : (J (4*T) ((4*T)^6) H : ℝ) ≤ 2^(1000*(4*T)^15) *
      (H:ℝ)^(2*((4*T:ℕ):ℝ)^6 - K (4*T) + 1/((4*T:ℕ):ℝ)^4)) :
    (J (4*T) ((4*T)^6) H : ℝ) * (H:ℝ)^K (4*T) ≤
      2^(1000*(4*T)^15) * (H:ℝ)^(2*(4*T)^6) * reserve T P := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  refine (mul_le_mul_of_nonneg_right hvm (by positivity)).trans ?_
  have he : 2*((4*T:ℕ):ℝ)^6 - K (4*T) + 1/((4*T:ℕ):ℝ)^4 + ↑(K (4*T)) =
      ↑(2*(4*T)^6 : ℕ) + 1/(4*(T:ℝ))^4 := by push_cast; ring
  rw [mul_assoc]
  rw [← Real.rpow_natCast _ (K (4*T)),← Real.rpow_add hp,he,Real.rpow_add hp,
    Real.rpow_natCast,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.slack hH') (by positivity)

theorem Scale.short_sum (h : Scale T P) {α : ℕ → Fin (4*T) → ℝ} {i : Fin (4*T)}
    {S : Finset ℕ} (hH : 0 < H) (hH' : (H:ℝ) ≤ P)
    (hQ : reserve T P ^ T ≤ Y) (hcard : (S.card:ℝ) ≤ 5*Y)
    (ha : Spaced i H Y (reserve T P ^ T) S α)
    (hvm : (J (4*T) ((4*T)^6) H : ℝ) ≤ 2^(1000*(4*T)^15) *
      (H:ℝ)^(2*((4*T:ℕ):ℝ)^6 - K (4*T) + 1/((4*T:ℕ):ℝ)^4)) :
    ∑ n ∈ S, ‖short H (α n)‖ ≤ Y*H/(2*P^(sigma T)) := by
  have hk : 1 ≤ 4*T := by have := h.large; omega
  have hs := Nat.one_le_pow 6 _ hk
  have hr : 0 < reserve T P := zero_lt_one.trans_le h.base
  have hp := h.p
  have hq : 0 < reserve T P ^ T := by positivity
  have hc := (exponential_cost hk).trans h.big
  apply growth hs (hq.trans_le hQ) (by positivity) hr hq
    hH (by positivity) (short_power hH hs hq hQ hcard ha)
    (h.mean_budget hH hH' hvm) _ h.cost (pow_le_pow_right₀ h.base (by have := h.large; omega))
  push_cast at hc ⊢
  exact hc

end Singmaster.Taylor
