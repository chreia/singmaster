module

public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# Divisibility for a product of consecutive integers

A common divisor of the products obtained by deleting one term divides
the factorial of the length less one. Removing the two endpoints gives
a short induction with no need to compute the coefficients of the
alternating binomial identity.
-/

@[expose] public section

namespace Singmaster.Directions.Line

open Nat Finset

variable {z u m B L : ℕ}

/-- Clear the denominators first, so only positive integers occur. -/
theorem cancel_interval (hu : 0 < u)
    (h : ∀ i ≤ m, z * (u+i) ∣ B * u.ascFactorial (m+1)) :
    z ∣ B * m.factorial := by
  induction m generalizing u B with
  | zero =>
    have hi := h 0 (by omega)
    simp only [Nat.add_zero, ascFactorial_succ, ascFactorial_zero, mul_one] at hi
    simpa using Nat.dvd_of_mul_dvd_mul_right hu hi
  | succ m ih =>
    have hl : z ∣ B * (u + (m+1)) * m.factorial := by
      apply ih (u := u) hu
      intro i hi
      rw [mul_assoc B, ← ascFactorial_succ]
      exact h i (by omega)
    have hr : z ∣ B * u * m.factorial := by
      apply ih (u := u+1) (by omega)
      intro i hi
      rw [show u+1+i = u+(i+1) by omega, mul_assoc B, succ_ascFactorial,
        ← ascFactorial_succ]
      exact h (i+1) (by omega)
    rw [Nat.factorial_succ, Nat.dvd_add_iff_right hr]
    convert hl using 1
    ring

theorem term_dvd {i : ℕ} (hi : i < m) : u + i ∣ u.ascFactorial m := by
  rw [ascFactorial_eq_prod_range]
  exact dvd_prod_of_mem _ (mem_range.mpr hi)

/-- A common bound on the gcd's replaces the complete interval at a
cost of just one factorial. -/
theorem gcd_interval (hu : 0 < u) (hm : 0 < m)
    (h : z ∣ B * u.ascFactorial m)
    (hg : ∀ i < m, z.gcd (u+i) ∣ L) :
    z ∣ L * B * (m-1).factorial := by
  apply cancel_interval hu
  rw [Nat.sub_add_cancel hm]
  intro i hi
  have hj : i < m := by omega
  rw [← gcd_mul_lcm, mul_assoc L]
  exact Nat.mul_dvd_mul (hg i hj)
    (Nat.lcm_dvd h (dvd_mul_of_dvd_right (term_dvd hj) _))

/-- Product over all terms dividing a given common multiple. -/
def part (u L i : ℕ) := if u+i ∣ L then u+i else 1

theorem part_dvd (hu : 0 < u) (hm : 0 < m) :
    (∏ i ∈ range m, part u L i) ∣ L * (m-1).factorial := by
  let f (i : ℕ) := if u+i ∣ L then 1 else u+i
  have he : u.ascFactorial m = (∏ i ∈ range m, part u L i) * (∏ i ∈ range m, f i) := by
    rw [ascFactorial_eq_prod_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by unfold part f; split <;> simp
  apply cancel_interval hu
  rw [Nat.sub_add_cancel hm, he]
  intro i hi
  rw [mul_left_comm L]
  refine Nat.mul_dvd_mul dvd_rfl ?_
  by_cases h : u+i ∣ L
  · exact dvd_mul_of_dvd_left h _
  · apply dvd_mul_of_dvd_right
    simpa [f, h] using dvd_prod_of_mem f (mem_range.mpr (show i < m by omega))

theorem part_pos (hu : 0 < u) (i : ℕ) : 0 < part u L i := by
  unfold part
  split <;> omega

theorem part_lower (hu : 0 < u)
    (h : ∀ i, i+1 < m → u+i ∣ L ∨ u+(i+1) ∣ L) :
    u^(m/2) ≤ ∏ i ∈ range m, part u L i := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using Nat.one_le_of_lt (part_pos (L := L) hu 0)
  | more m ih _ =>
    rw [show (m+2)/2 = m/2+1 by omega, pow_succ, prod_range_succ, prod_range_succ, mul_assoc]
    refine Nat.mul_le_mul (ih (fun i hi => h i (by omega))) ?_
    rcases h m (by omega) with hl | hr
    · apply le_trans _ (Nat.le_mul_of_pos_right _ (part_pos hu (m+1)))
      rw [part, ite_eq_left hl]
      omega
    · apply le_trans _ (Nat.le_mul_of_pos_left _ (part_pos hu m))
      rw [part, ite_eq_left hr]
      omega

/-- A positive integer divisible by at least one term of every adjacent
pair in the interval must be large. -/
theorem half_interval (hu : 0 < u) (hm : 0 < m) (hL : 0 < L)
    (h : ∀ i, i+1 < m → u+i ∣ L ∨ u+(i+1) ∣ L) :
    u^(m/2) ≤ L * (m-1).factorial :=
  (part_lower hu h).trans (Nat.le_of_dvd (Nat.mul_pos hL (factorial_pos _)) (part_dvd hu hm))

end Singmaster.Directions.Line
