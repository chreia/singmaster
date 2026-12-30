/- Adapted partial summation to the half-open interval (P,4P]. -/
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
module

public import Pascal.Numeric.VaughanSeries

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Vaughan

open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Partial summation with nonnegative increasing weights. -/
theorem abel (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : Monotone w) (u : ℕ → ℂ) (k₀ k₁ : ℕ)
    (S : ℝ) (hS0 : 0 ≤ S)
    (hS : ∀ k ∈ Finset.Icc k₀ k₁, ‖∑ k' ∈ Finset.Icc k₀ k, u k'‖ ≤ S) :
    ‖∑ k ∈ Finset.Icc k₀ k₁, (w k : ℂ) * u k‖ ≤ 2 * w k₁ * S := by
  by_cases hk : k₀ ≤ k₁
  swap
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    have := hw0 k₁
    positivity
  have key : ∀ n, k₀ ≤ n → n ≤ k₁ →
      ‖∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k - (w n : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k‖ ≤
        S * (w n - w k₀) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; simp
    | succ n hn ih =>
      intro hn1
      have ih := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hS' := hS n (Finset.mem_Icc.2 ⟨hn, by omega⟩)
      have hmono : w n ≤ w (n + 1) := hw (Nat.le_succ n)
      have e : ∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k + (w (n + 1) : ℂ) * u (n + 1) -
          (w (n + 1) : ℂ) * (∑ k ∈ Finset.Icc k₀ n, u k + u (n + 1)) =
          (∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k - (w n : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k) +
            (((w n - w (n + 1) : ℝ)) : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k := by
        push_cast; ring
      rw [e]
      calc _ ≤ ‖∑ k ∈ Finset.Icc k₀ n, (w k : ℂ) * u k -
            (w n : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k‖ +
            ‖(((w n - w (n + 1) : ℝ)) : ℂ) * ∑ k ∈ Finset.Icc k₀ n, u k‖ := norm_add_le _ _
        _ ≤ S * (w n - w k₀) + (w (n + 1) - w n) * S := by
          gcongr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          gcongr
          · linarith
        _ = S * (w (n + 1) - w k₀) := by ring
  have h1 := key k₁ hk le_rfl
  have h2 := hS k₁ (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)
  have h3 : ‖(w k₁ : ℂ) * ∑ k ∈ Finset.Icc k₀ k₁, u k‖ ≤ w k₁ * S := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 k₁)]
    exact mul_le_mul_of_nonneg_left h2 (hw0 k₁)
  have h4 := hw0 k₀
  calc ‖∑ k ∈ Finset.Icc k₀ k₁, (w k : ℂ) * u k‖
      = ‖(∑ k ∈ Finset.Icc k₀ k₁, (w k : ℂ) * u k -
          (w k₁ : ℂ) * ∑ k ∈ Finset.Icc k₀ k₁, u k) +
          (w k₁ : ℂ) * ∑ k ∈ Finset.Icc k₀ k₁, u k‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ S * (w k₁ - w k₀) + w k₁ * S := add_le_add h1 h3
    _ ≤ 2 * w k₁ * S := by nlinarith

theorem harmonic_bound (n : ℕ) : ∑ m ∈ Icc 1 n, 1 / (m : ℝ) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 n)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have e := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div h.ne' (by positivity)] at e
    have he : (n:ℝ)/(n+1) - 1 = -(1/((n:ℝ)+1)) := by field_simp; ring
    rw [he] at e
    push_cast
    linarith

theorem row {m : ℕ} {P : ℝ} (hp : 0 < P) (hm : 1 ≤ m) (f : ℕ → ℂ)
    (A B : ArithmeticFunction ℝ) :
    ∑ k ∈ Icc 1 ⌊4*P⌋₊, cell P f A B m k =
      (A m : ℂ) * ∑ k ∈ Icc (⌊P/m⌋₊ + 1) ⌊4*(P/m)⌋₊, (B k : ℂ) * f (m*k) := by
  have m₀ : (0:ℝ) < m := by exact_mod_cast hm
  have m₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb : ⌊4*(P/m)⌋₊ ≤ ⌊4*P⌋₊ := by
    rw [← mul_div_assoc]
    exact Nat.floor_le_floor (div_le_self (by positivity) m₁)
  have hfil : (Icc 1 ⌊4*P⌋₊).filter (fun k => m*k ∈ band P) =
      Icc (⌊P/m⌋₊ + 1) ⌊4*(P/m)⌋₊ := by
    ext k
    have h1 : ⌊P/m⌋₊ + 1 ≤ k ↔ ⌊P⌋₊ < m*k := by
      rw [Nat.succ_le_iff, Nat.floor_lt (by positivity), Nat.floor_lt hp.le,
        div_lt_iff₀ m₀, Nat.cast_mul, mul_comm]
    have h2 : k ≤ ⌊4*(P/m)⌋₊ ↔ m*k ≤ ⌊4*P⌋₊ := by
      rw [← mul_div_assoc, Nat.le_floor_iff (by positivity), Nat.le_floor_iff (by positivity),
        le_div_iff₀ m₀, Nat.cast_mul, mul_comm]
    simp only [mem_filter, mem_Icc, band, mem_Ioc, ← h1, ← h2]
    omega
  unfold cell
  rw [← sum_filter, hfil, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem harmonic_scale {T : ℕ} {P : ℝ} (s : Scale T P) :
    ∑ m ∈ Icc 1 ⌊4*P⌋₊, 1 / (m : ℝ) ≤ 11*Real.log P := by
  have hp : 0 < P := zero_lt_one.trans s.pos
  have hx : (⌊4*P⌋₊ : ℝ) ≤ 8*P := (Nat.floor_le (by positivity : 0 ≤ 4*P)).trans (by linarith)
  exact (harmonic_bound _).trans (by linarith [bounded_log s hx, scale_log s])

end Singmaster.Numeric.Vaughan
