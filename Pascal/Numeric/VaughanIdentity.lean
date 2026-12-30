/- Adapted the Vaughan identity and coefficient bounds to the cutoff P^(1/4). -/
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
module

public import Pascal.Numeric.API
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Vaughan's identity

Iwaniec–Kowalski, Proposition 13.4, the decomposition of the von Mangoldt function used in the
proof of Proposition 1.12 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen. With `μ_{≤y}` and
`Λ_{≤z}` the truncations of `μ` and `Λ` to arguments `≤ y` and `≤ z`, and `*` the Dirichlet
convolution,

  `Λ = Λ_{≤z} + μ_{≤y} * log - μ_{≤y} * 1 * Λ_{≤z} + μ_{>y} * 1 * Λ_{>z}`.

For `n > z` the first term vanishes (`vonMangoldt_eq_vaughan`).
-/

noncomputable section
namespace Singmaster.Numeric.Vaughan

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The truncation of an arithmetic function to arguments `n ≤ y`. -/
noncomputable def truncLE (f : ArithmeticFunction ℝ) (y : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ y then f n else 0, by simp⟩

@[simp]
theorem truncLE_apply (f : ArithmeticFunction ℝ) (y : ℝ) (n : ℕ) :
    truncLE f y n = if (n : ℝ) ≤ y then f n else 0 :=
  rfl

/-- **Vaughan's identity**, as an identity of arithmetic functions. -/
theorem vaughan_identity (y z : ℝ) :
    (Λ : ArithmeticFunction ℝ) = truncLE Λ z + truncLE (μ : ArithmeticFunction ℝ) y * log -
      truncLE (μ : ArithmeticFunction ℝ) y * (ζ : ArithmeticFunction ℝ) * truncLE Λ z +
      ((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) y) *
        (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ z) := by
  have h1 : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  rw [← vonMangoldt_mul_zeta]
  linear_combination (truncLE Λ z - Λ) * h1

/-- **Vaughan's identity at `n > z`**: `Λ(n) = (μ_{≤y} * log)(n) - (μ_{≤y} * 1 * Λ_{≤z})(n)
+ (μ_{>y} * 1 * Λ_{>z})(n)`. -/
theorem vonMangoldt_eq_vaughan (y z : ℝ) {n : ℕ} (hn : z < n) :
    Λ n = (truncLE (μ : ArithmeticFunction ℝ) y * log) n -
      (truncLE (μ : ArithmeticFunction ℝ) y * (ζ : ArithmeticFunction ℝ) * truncLE Λ z) n +
      (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) y) *
        (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ z)) n := by
  conv_lhs => rw [vaughan_identity y z]
  simp only [add_apply, sub_apply, truncLE_apply, ite_eq_right (not_le.2 hn), zero_add]

/-- Parameter common to both truncations. -/
noncomputable def vY (P : ℝ) : ℝ := P ^ (1 / 4 : ℝ)

/-- `μ_{≤y} * log`. -/
noncomputable def vT1 (P : ℝ) : ArithmeticFunction ℝ :=
  truncLE (μ : ArithmeticFunction ℝ) (vY P) * ArithmeticFunction.log

/-- `μ_{≤y} * Λ_{≤z}`, supported on `[1, P ^ (1/2)]`, bounded by `log`. -/
noncomputable def vA (P : ℝ) : ArithmeticFunction ℝ :=
  truncLE (μ : ArithmeticFunction ℝ) (vY P) * truncLE Λ (vY P)

/-- `μ_{>y} = μ - μ_{≤y}`. -/
noncomputable def vB (P : ℝ) : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) (vY P)

/-- `1 * Λ_{>z}`, supported on `k > z`, bounded by `log`. -/
noncomputable def vC (P : ℝ) : ArithmeticFunction ℝ :=
  (ζ : ArithmeticFunction ℝ) * (Λ - truncLE Λ (vY P))

theorem t1_nat_monotone_log : Monotone fun k : ℕ => ArithmeticFunction.log k := by
  intro a b hab
  simp only [ArithmeticFunction.log_apply]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

theorem t1_trunc_mu_le (y : ℝ) (n : ℕ) : |truncLE (μ : ArithmeticFunction ℝ) y n| ≤ 1 := by
  rw [truncLE_apply]
  split_ifs
  · rw [ArithmeticFunction.intCoe_apply]
    have := abs_moebius_le_one (n := n)
    exact_mod_cast this
  · simp

theorem t1_log_nat_le {P : ℝ} (hP : 1 ≤ P) {m : ℕ} (hm : (m : ℝ) ≤ P) :
    Real.log m ≤ Real.log P := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simpa using Real.log_nonneg hP
  · exact Real.log_le_log (by exact_mod_cast h0) hm

theorem t1_vA_apply_le (P : ℝ) (m : ℕ) : |vA P m| ≤ Real.log m := by
  unfold vA
  rw [ArithmeticFunction.mul_apply, ← ArithmeticFunction.vonMangoldt_sum,
    ← Nat.sum_divisorsAntidiagonal' (fun a b => (Λ b : ℝ))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  have h1 := t1_trunc_mu_le (vY P) x.1
  have h2 : |truncLE Λ (vY P) x.2| ≤ Λ x.2 := by
    rw [truncLE_apply]
    split_ifs
    · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    · simp
  calc |truncLE (μ : ArithmeticFunction ℝ) (vY P) x.1| * |truncLE Λ (vY P) x.2|
      ≤ 1 * Λ x.2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = Λ x.2 := one_mul _

theorem t1_vA_support {P : ℝ} (hP : 0 < P) (m : ℕ) (hm : P ^ (1 / 2 : ℝ) < m) : vA P m = 0 := by
  unfold vA
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have hxm : (x.1 : ℝ) * x.2 = m := by exact_mod_cast hx.1
  have hy : vY P * vY P = P ^ (1 / 2 : ℝ) := by
    unfold vY; rw [← Real.rpow_add hP]; norm_num
  have hy0 : 0 ≤ vY P := Real.rpow_nonneg hP.le _
  by_cases h1 : (x.1 : ℝ) ≤ vY P
  · by_cases h2 : (x.2 : ℝ) ≤ vY P
    · exfalso
      have : (x.1 : ℝ) * x.2 ≤ vY P * vY P :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) hy0
      linarith
    · simp [truncLE_apply, h2]
  · simp [truncLE_apply, h1]

theorem t2_vB_apply (P : ℝ) (m : ℕ) :
    vB P m = (μ m : ℝ) - if (m : ℝ) ≤ vY P then (μ m : ℝ) else 0 := by
  simp [vB]

theorem t2_vB_eq_zero {P : ℝ} {m : ℕ} (h : (m : ℝ) ≤ vY P) : vB P m = 0 := by
  rw [t2_vB_apply]
  simp [h]

theorem t2_abs_vB_le (P : ℝ) (m : ℕ) : |vB P m| ≤ 1 := by
  have h : |(μ m : ℝ)| ≤ 1 := by
    have := (abs_moebius_le_one (n := m))
    exact_mod_cast this
  rw [t2_vB_apply]
  split_ifs
  · simp
  · simpa using h

theorem t2_vC_apply (P : ℝ) (k : ℕ) :
    vC P k = ∑ d ∈ k.divisors, if (d : ℝ) ≤ vY P then 0 else Λ d := by
  unfold vC
  rw [coe_zeta_mul_apply]
  simp only [sub_apply, truncLE_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem t2_vC_eq_zero {P : ℝ} {k : ℕ} (h : (k : ℝ) ≤ vY P) : vC P k = 0 := by
  rw [t2_vC_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdk : d ≤ k := Nat.divisor_le hd
  have hd' : (d : ℝ) ≤ vY P := le_trans (by exact_mod_cast hdk) h
  simp [hd']

theorem t2_vC_nonneg (P : ℝ) (k : ℕ) : 0 ≤ vC P k := by
  rw [t2_vC_apply]
  refine Finset.sum_nonneg fun d _ => ?_
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem t2_vC_le (P : ℝ) (k : ℕ) : vC P k ≤ Real.log k := by
  rw [t2_vC_apply, ← vonMangoldt_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

theorem decomposition {P : ℝ} (h : 1 ≤ P) {n : ℕ} (hn : n ∈ band P) :
    Λ n = vT1 P n - (vA P * (ζ : ArithmeticFunction ℝ)) n + (vB P * vC P) n := by
  have hn' := (Finset.mem_Ioc.mp hn).1
  have hy : vY P < n := by
    refine lt_of_le_of_lt ?_ ((Nat.floor_lt (zero_le_one.trans h)).mp hn')
    unfold vY
    exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq
      (Real.rpow_one P)
  rw [vonMangoldt_eq_vaughan (vY P) _ hy]
  unfold vA vT1 vB vC
  rw [mul_right_comm _ (ζ : ArithmeticFunction ℝ) (truncLE Λ _), mul_assoc _ _ (Λ - _)]

end Singmaster.Numeric.Vaughan
