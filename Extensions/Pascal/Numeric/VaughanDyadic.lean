/- Adapted the interval decomposition to exact dyadic blocks. -/
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
module

public import Pascal.Numeric.VaughanTypeI

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Vaughan

open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {T j l : ℕ} {P V a b : ℝ}

def node (P : ℝ) (r : ℕ) : ℝ := vY P * 2^r

def levels (P : ℝ) : ℕ := ⌈20 * Real.log P⌉₊

def dyad (P V : ℝ) (f : ℕ → ℂ) : ℂ :=
  ∑ u ∈ Icc 1 ⌊4*P⌋₊,
    ∑ v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊, cell P f (vB P) (vC P) u v

theorem levels_le (s : Scale T P) : (levels P : ℝ) ≤ 21 * Real.log P := by
  let h := scale_log s
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ 20 * Real.log P)).le.trans (by linarith)

theorem node_low (s : Scale T P) (r : ℕ) : vY P ≤ node P r :=
  le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans s.pos.le) _)
    (one_le_pow₀ (by norm_num))

theorem node_mono (s : Scale T P) : Monotone (node P) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
    (Real.rpow_nonneg (zero_le_one.trans s.pos.le) _)

theorem node_high (s : Scale T P) : 4*P ≤ node P (levels P) := by
  have h : 1 ≤ Real.log P := scale_log s
  have hp : 0 < P := zero_lt_one.trans s.pos
  have h2 : 1/2 ≤ Real.log 2 := by
    have hx := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hx
    linarith
  have h3 : 20 * Real.log P ≤ levels P := Nat.le_ceil _
  have h4 : 1 ≤ vY P := Real.one_le_rpow s.pos.le (by norm_num)
  have hi : 4 * P ≤ (2:ℝ)^(levels P) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    calc
      _ ≤ Real.log (8*P) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ 10*Real.log P := log_bound h hp
      _ = 20*Real.log P*(1/2) := by ring
      _ ≤ _ := mul_le_mul h3 h2 (by norm_num) (by positivity)
  exact hi.trans (le_mul_of_one_le_left (by positivity) h4)

theorem telescope (x : ℕ → ℕ) (hx : Monotone x) (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Ioc (x 0) (x n), f m =
      ∑ r ∈ range n, ∑ m ∈ Ioc (x r) (x (r+1)), f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    exact (sum_Ioc_consecutive f (hx (Nat.zero_le n)) (hx n.le_succ)).symm

theorem padded (s : Scale T P) (f : ℕ → ℂ) {u : ℕ} (hu : 1 ≤ u) :
    ∑ v ∈ Icc 1 ⌊4*P⌋₊, cell P f (vB P) (vC P) u v =
      ∑ v ∈ Ioc ⌊node P 0⌋₊ ⌊node P (levels P)⌋₊, cell P f (vB P) (vC P) u v := by
  trans ∑ v ∈ Icc 1 ⌊node P (levels P)⌋₊, cell P f (vB P) (vC P) u v
  · apply sum_subset (Icc_subset_Icc le_rfl (Nat.floor_le_floor (node_high s)))
    intro v hv he
    have ho : u*v ∉ band P := by
      intro hh
      exact he (mem_Icc.mpr ⟨(mem_Icc.mp hv).1,
        (Nat.le_mul_of_pos_left v hu).trans (mem_Ioc.mp hh).2⟩)
    simp [cell, ho]
  · symm
    apply sum_subset
    · intro v hv
      rw [mem_Ioc] at hv
      exact mem_Icc.mpr ⟨by omega, hv.2⟩
    · intro v hv he
      have hle : v ≤ ⌊node P 0⌋₊ := not_lt.mp (fun hlt => he
        (mem_Ioc.mpr ⟨hlt, (mem_Icc.mp hv).2⟩))
      have hvY : (v:ℝ) ≤ vY P := by
        simp only [node, pow_zero, mul_one] at hle
        exact (Nat.le_floor_iff (Real.rpow_nonneg (zero_le_one.trans s.pos.le) _)).mp hle
      simp [cell, t2_vC_eq_zero hvY]

theorem dyadic (s : Scale T P) (f : ℕ → ℂ) :
    series P f (vB P * vC P) = ∑ r ∈ range (levels P), dyad P (node P r) f := by
  rw [convolution]
  unfold dyad
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have hm : Monotone (fun r => ⌊node P r⌋₊) :=
    fun _ _ h => Nat.floor_le_floor (node_mono s h)
  rw [padded s f (mem_Icc.mp hu).1, telescope _ hm]
  exact sum_congr rfl fun r _ => by rw [show node P (r+1) = 2*node P r by unfold node; ring]

theorem dyad_zero (s : Scale T P) (f : ℕ → ℂ) (hV : 4 * P ^ (3/4:ℝ) < V) :
    dyad P V f = 0 := by
  have hp : 0 < P := zero_lt_one.trans s.pos
  have hv : 0 < V := lt_trans (by positivity) hV
  have hy : 0 < vY P := Real.rpow_pos_of_pos hp _
  refine sum_eq_zero fun u _ => sum_eq_zero fun v hh => ?_
  by_cases hu : (u:ℝ) ≤ vY P
  · simp [cell, t2_vB_eq_zero hu]
  have hv' : V < (v:ℝ) := (Nat.floor_lt hv.le).mp (mem_Ioc.mp hh).1
  have hvu : 4*P < (u:ℝ)*v :=
    calc
      _ = vY P * (4 * P ^ (3/4:ℝ)) := by
        unfold vY
        rw [mul_left_comm, ← Real.rpow_add hp]
        norm_num
      _ < _ := (mul_lt_mul_of_pos_left (hV.trans hv') hy).trans_le
        (mul_le_mul_of_nonneg_right (le_of_not_ge hu) (Nat.cast_nonneg _))
  have hout : u*v ∉ band P := by
    intro huv
    have hle := (Nat.le_floor_iff (by positivity : 0 ≤ 4*P)).mp (mem_Ioc.mp huv).2
    rw [Nat.cast_mul] at hle
    exact hvu.not_ge hle
  simp [cell, hout]

end Singmaster.Numeric.Vaughan
