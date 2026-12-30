module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# A bound for the geometric mean of symmetric products

For positive factors B - d, suppose each loss d is nonnegative and
g d ≤ (g - 1) B. If A is the average loss then the geometric mean
lies between B - g A and B - A. The harmonic mean gives the lower
bound after a pointwise comparison of the reciprocals.
-/

@[expose] public section
noncomputable section
namespace Singmaster.Directions.Equal

open Finset Real

theorem mean_bounds {ι : Type*} (s : Finset ι) (d : ι → ℝ) {g B A : ℝ}
    (hs : s.Nonempty) (hg : 0 < g) (hB : 0 < B)
    (hd : ∀ i ∈ s, 0 ≤ d i ∧ g*d i ≤ (g-1)*B)
    (hA : ∑ i ∈ s, d i = s.card * A) :
    B-g*A ≤ (∏ i ∈ s, (B-d i))^((s.card:ℝ)⁻¹) ∧
    (∏ i ∈ s, (B-d i))^((s.card:ℝ)⁻¹) ≤ B-A := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hw : 0 < ∑ _i ∈ s, (1:ℝ) := by simpa using hn
  have hpos (i : ι) (hi : i ∈ s) : 0 < B - d i := by
    apply pos_of_mul_pos_right _ hg.le
    linarith only [(hd i hi).2,hB]
  have ha : 0 ≤ A := by
    apply nonneg_of_mul_nonneg_right _ hn
    rw [← hA]
    exact sum_nonneg fun i hi => (hd i hi).1
  constructor
  · have hl := Real.harm_mean_le_geom_mean s (fun _ => 1) (fun i => B-d i)
      (fun _ _ => one_pos) hw hpos
    simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one] at hl
    have hsum : 0 < ∑ i ∈ s, 1 / (B - d i) :=
      sum_pos (fun i hi => one_div_pos.mpr (hpos i hi)) hs
    have hbound : B^2 * (∑ i ∈ s, 1/(B-d i)) ≤ s.card * (B + g*A) := by
      rw [mul_sum]
      calc
        _ ≤ ∑ i ∈ s, (B + g*d i) := by
          apply sum_le_sum
          intro i hi
          rw [← mul_div_assoc,mul_one]
          apply (div_le_iff₀ (hpos i hi)).mpr
          linarith only [mul_le_mul_of_nonneg_right (hd i hi).2 (hd i hi).1]
        _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,hA]; ring
    have hf : 0 < B + g*A := by positivity
    apply le_trans _ hl
    calc
      B-g*A ≤ B^2/(B+g*A) := by
        apply (le_div_iff₀ hf).mpr
        linarith only [sq_nonneg (g*A)]
      _ ≤ _ := (div_le_div_iff₀ hf hsum).mpr hbound
  · have hu := Real.geom_mean_le_arith_mean s (fun _ => 1) (fun i => B-d i)
      (fun _ _ => zero_le_one) hw (fun i hi => (hpos i hi).le)
    simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at hu
    apply le_trans hu
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hA]
    exact (div_le_iff₀ hn).mpr (by ring_nf; exact le_rfl)

def dev (k i : ℕ) : ℝ := (i:ℝ) - ((k:ℝ)-1)/2

private def cube (x : ℝ) : ℝ := x^3/3 - x^2/2 + x/6

private theorem sum_squares (x : ℝ) (k : ℕ) :
    ∑ i ∈ range k, ((i:ℝ) - x)^2 = cube (k-x) - cube (-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold cube
    ring

theorem dev_sum (k : ℕ) :
    ∑ i ∈ range k, (dev k i)^2 = k * (((k:ℝ)^2-1)/12) := by
  unfold dev
  rw [sum_squares]
  unfold cube
  ring

theorem dev_sq {i k : ℕ} (hi : i ∈ range k) :
    (dev k i)^2 ≤ (k:ℝ)^2/4 := by
  have hh : (i:ℝ) + 1 ≤ k := by exact_mod_cast (show i+1 ≤ k from mem_range.mp hi)
  have h₁ : -(k:ℝ)/2 ≤ dev k i := by unfold dev; linarith [Nat.cast_nonneg (α := ℝ) i]
  have h₂ : dev k i ≤ (k:ℝ)/2 := by unfold dev; linarith
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem centered_product {a k : ℕ} {x : ℝ} (ha : k ≤ a)
    (hx : x = (a:ℝ) - ((k:ℝ)-1)/2) :
    (∏ i ∈ range k, (x^2 - (dev k i)^2)) = (a.descFactorial k : ℝ)^2 := by
  let F (i : ℕ) : ℝ := (a:ℝ) - i
  have he : ∏ i ∈ range k, F i = (a.descFactorial k : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_sub ((mem_range.mp hi).le.trans ha)]
  calc
    _ = ∏ i ∈ range k, (F i * F (k-1-i)) := by
      apply prod_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      unfold dev F
      rw [hx,Nat.cast_sub (show i ≤ k-1 by omega), Nat.cast_sub (show 1 ≤ k by omega),
        Nat.cast_one]
      ring
    _ = _ := by rw [prod_mul_distrib, prod_range_reflect, he, sq]

end Singmaster.Directions.Equal
