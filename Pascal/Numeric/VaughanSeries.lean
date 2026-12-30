/- Adapted the convolution sum to the half-open interval (P,4P]. -/
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
module

public import Pascal.Numeric.VaughanIdentity

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Vaughan

open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- One coefficient sum on the interval (P,4P]. -/
def series (P : ℝ) (f : ℕ → ℂ) (a : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ band P, (a n : ℂ) * f n

def cell (P : ℝ) (f : ℕ → ℂ) (a b : ArithmeticFunction ℝ) (u v : ℕ) : ℂ :=
  if u*v ∈ band P then (a u : ℂ) * (b v : ℂ) * f (u*v) else 0

theorem split {P : ℝ} (hP : 1 ≤ P) (f : ℕ → ℂ) :
    series P f Λ = series P f (vT1 P) - series P f (vA P * ζ) + series P f (vB P * vC P) := by
  unfold series
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [decomposition hP hn]
  push_cast
  ring

/-- Collect the product fibers of a convolution inside a common box. -/
theorem convolution (P : ℝ) (f : ℕ → ℂ) (a b : ArithmeticFunction ℝ) :
    series P f (a*b) = ∑ u ∈ Icc 1 ⌊4*P⌋₊, ∑ v ∈ Icc 1 ⌊4*P⌋₊, cell P f a b u v := by
  set B := ⌊4*P⌋₊
  unfold cell
  rw [← sum_product', ← sum_filter,
    ← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1*x.2)
      (t := band P) (fun _ hx => (mem_filter.mp hx).2)]
  refine sum_congr rfl fun n hn => ?_
  have hn1 := (mem_Ioc.mp hn).1
  have hnB : n ≤ B := (mem_Ioc.mp hn).2
  have hfib : ((Icc 1 B ×ˢ Icc 1 B).filter
      (fun x : ℕ × ℕ => x.1*x.2 ∈ band P)).filter (fun x => x.1*x.2 = n) =
      Nat.divisorsAntidiagonal n := by
    ext x
    simp only [mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨_, he⟩
      exact ⟨he, by omega⟩
    · rintro ⟨he, hne⟩
      have hx1 : x.1 ≠ 0 := fun h => by simp [h] at he; omega
      have hx2 : x.2 ≠ 0 := fun h => by simp [h] at he; omega
      have h1 : x.1 ≤ n := he ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hx2)
      have h2 : x.2 ≤ n := he ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx1)
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, he ▸ hn⟩, he⟩
  rw [hfib, ArithmeticFunction.mul_apply]
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]

theorem log_bound {P : ℝ} (hlog : 1 ≤ Real.log P) (hp : 0 < P) :
    Real.log (8 * P) ≤ 10 * Real.log P := by
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

theorem scale_log {T : ℕ} {P : ℝ} (s : Scale T P) : 1 ≤ Real.log P :=
  s.log_one

theorem bounded_log {T n : ℕ} {P : ℝ} (s : Scale T P) (hn : (n:ℝ) ≤ 8*P) :
    Real.log n ≤ 10*Real.log P := by
  have hp : 0 < P := zero_lt_one.trans s.pos
  exact (t1_log_nat_le (by linarith [s.pos]) hn).trans (log_bound (scale_log s) hp)

end Singmaster.Numeric.Vaughan
