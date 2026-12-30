/- Adapted to Lean modules. -/
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
module

public import Pascal.Numeric.API
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Bilinear

open Finset Real

/-- Cauchy–Schwarz over the block variable, then expansion of the square. -/
theorem cauchy (B J : Finset ℕ) (β γ : ℕ → ℂ) (u : ℕ → ℕ → ℂ) (G : ℝ)
    (hβ : ∀ m, ‖β m‖ ≤ 1) (hγ : ∀ k ∈ J, ‖γ k‖ ≤ G) :
    ‖∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k‖ ^ 2 ≤
      B.card * G ^ 2 * ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖ := by
  set T : ℕ → ℂ := fun m => ∑ k ∈ J, γ k * u m k with hT
  have hS : ∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k = ∑ m ∈ B, β m * T m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h1 : ‖∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k‖ ≤ ∑ m ∈ B, ‖T m‖ := by
    rw [hS]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
    calc ‖β m‖ * ‖T m‖ ≤ 1 * ‖T m‖ := mul_le_mul_of_nonneg_right (hβ m) (norm_nonneg _)
      _ = ‖T m‖ := one_mul _
  have h2 : (∑ m ∈ B, ‖T m‖) ^ 2 ≤ B.card * ∑ m ∈ B, ‖T m‖ ^ 2 :=
    by simpa using (Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun m => ‖T m‖))
  have h3 : (((∑ m ∈ B, ‖T m‖ ^ 2 : ℝ)) : ℂ) =
      ∑ k ∈ J, ∑ k' ∈ J, γ k * (starRingEnd ℂ) (γ k') *
        ∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k') := by
    push_cast
    have : ∀ m ∈ B, ((‖T m‖ : ℂ)) ^ 2 =
        ∑ k ∈ J, ∑ k' ∈ J, γ k * (starRingEnd ℂ) (γ k') *
          (u m k * (starRingEnd ℂ) (u m k')) := by
      intro m _
      have := Complex.mul_conj' (T m)
      rw [← this, hT, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [map_mul]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
  have h4 : ∑ m ∈ B, ‖T m‖ ^ 2 ≤
      G ^ 2 * ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖ := by
    have h5 : ∑ m ∈ B, ‖T m‖ ^ 2 =
        ‖∑ k ∈ J, ∑ k' ∈ J, γ k * (starRingEnd ℂ) (γ k') *
          ∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖ := by
      rw [← h3, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun m _ => sq_nonneg _
    rw [h5, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k' hk' => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hG : 0 ≤ G := (norm_nonneg _).trans (hγ k hk)
    have : ‖γ k‖ * ‖γ k'‖ ≤ G ^ 2 := by
      rw [sq]
      exact mul_le_mul (hγ k hk) (hγ k' hk') (norm_nonneg _) hG
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  calc ‖∑ m ∈ B, ∑ k ∈ J, β m * γ k * u m k‖ ^ 2 ≤ (∑ m ∈ B, ‖T m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ B.card * ∑ m ∈ B, ‖T m‖ ^ 2 := h2
    _ ≤ B.card * (G ^ 2 * ∑ k ∈ J, ∑ k' ∈ J, ‖∑ m ∈ B, u m k * (starRingEnd ℂ) (u m k')‖) :=
        mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = _ := by ring


/-- The near neighbors of any given cofactor fit in a real interval of length twice
the separation radius. -/
theorem countClose (J : Finset ℕ) (x R : ℝ) (hR : 1 ≤ R) :
    ((J.filter (fun v : ℕ => |x - (v:ℝ)| ≤ R)).card : ℝ) ≤ 3*R := by
  set E := J.filter (fun v : ℕ => |x - (v:ℝ)| ≤ R)
  by_cases he : E.Nonempty
  · let v := E.min' he
    let w := E.max' he
    have hv : v ∈ E := E.min'_mem he
    have hw : w ∈ E := E.max'_mem he
    have hvw : v ≤ w := E.min'_le _ hw
    have hI : E ⊆ Icc v w :=
      fun u hu => mem_Icc.mpr ⟨E.min'_le _ hu, E.le_max' _ hu⟩
    have hv₁ := (abs_sub_le_iff.mp (mem_filter.mp hv).2).1
    have hw₂ := (abs_sub_le_iff.mp (mem_filter.mp hw).2).2
    have hc : (E.card : ℝ) ≤ ((Icc v w).card : ℝ) := by exact_mod_cast card_le_card hI
    apply hc.trans
    rw [Nat.card_Icc, Nat.cast_sub (by omega : v ≤ w+1)]
    push_cast
    linarith
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    linarith

theorem rowSum {V Y R Q : ℝ} {J : Finset ℕ} (hV : 0 < V) (hY : 0 < Y)
    (hR : 1 ≤ V * R) (hRQ : R ≤ Q) (hcard : (J.card : ℝ) ≤ 2*V)
    (f : ℕ → ℝ) (v : ℕ)
    (htriv : ∀ w ∈ J, f w ≤ 4*Y) (hfar : ∀ w ∈ J, V * R < |(v:ℝ) - w| → f w ≤ Y * Q) :
    ∑ w ∈ J, f w ≤ 14 * V * Y * Q := by
  have hQ : 0 < Q := by
    have hR' : 0 < R := pos_of_mul_pos_right (by linarith : 0 < V * R) hV.le
    exact hR'.trans_le hRQ
  calc
    _ ≤ ∑ w ∈ J, ((if |(v:ℝ) - w| ≤ V * R then 4*Y else 0) + Y * Q) := by
      refine sum_le_sum fun w hw => ?_
      split
      · exact (htriv w hw).trans (le_add_of_nonneg_right (by positivity))
      · rename_i h
        rw [zero_add]
        exact hfar w hw (lt_of_not_ge h)
    _ = ((J.filter (fun w : ℕ => |(v:ℝ) - w| ≤ V * R)).card:ℝ)*(4*Y)
        + (J.card : ℝ)*(Y*Q) := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ 3*(V*Q)*(4*Y) + 2*V*(Y*Q) := by
      have he := (countClose J v _ hR).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRQ hV.le) (by norm_num))
      exact add_le_add (mul_le_mul_of_nonneg_right he (by positivity))
        (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = _ := by ring

end Singmaster.Numeric.Bilinear
