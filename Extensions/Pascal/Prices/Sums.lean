module

public import Pascal.Prices.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite sums for a dyadic path

Each block contains four steps. The inverse apertures increase by
a factor of two up to the middle block and decrease after it.
-/

@[expose] public section

namespace Singmaster.Prices

open Finset

def peak (k j : ℕ) : ℕ := min j (k-1-j)
def v (r k : ℕ) (i : Fin (4*k)) : ℕ := r + peak k (i.val/4)
def u (r k : ℕ) (i : Fin (4*k)) : ℕ := 2^v r k i

theorem block_sum {R : Type*} [CommSemiring R] (f : ℕ → R) (k : ℕ) :
    (∑ i : Fin (4*k), f (i.val/4)) = 4 * ∑ j ∈ range k, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i/4))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ f, mul_add]
    congr 1
    have h : (∑ i ∈ range 4, f ((4*k+i)/4)) = ∑ _ ∈ range 4, f k := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [show (4*k+i)/4 = k by omega]
    rw [h, sum_const, card_range, nsmul_eq_mul]
    norm_num

theorem geometric_sum (k : ℕ) :
    (∑ j ∈ range k, (1:ℚ)/2^j) = 2 - 2/2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

theorem peak_inverse (k : ℕ) :
    (∑ j ∈ range k, (1:ℚ)/2^peak k j) ≤ 4 := by
  calc
    _ ≤ ∑ j ∈ range k, ((1:ℚ)/2^j + 1/2^(k-1-j)) := by
      apply sum_le_sum
      intro j _
      unfold peak
      rcases le_total j (k-1-j) with h|h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_range_reflect (fun i => (1:ℚ)/2^i), geometric_sum]
      linarith only [show 0 ≤ (2:ℚ)/2^k by positivity]

theorem peak_forward (k : ℕ) : (∑ j ∈ range k, 2^peak k j * 4^j) ≤ 4^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (∑ j ∈ range k, 2^peak (k+1) j * 4^j) ≤
        2 * ∑ j ∈ range k, 2^peak k j * 4^j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [← mul_assoc, ← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold peak; omega))
    rw [sum_range_succ, show peak (k+1) k = 0 by unfold peak; omega, pow_zero, one_mul,
      pow_succ]
    omega

theorem inverse_sum (r k : ℕ) :
    (∑ i : Fin (4*k), (1:ℚ)/(u r k i)) ≤ 16/2^r := by
  simp only [u, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [block_sum (fun j => (1:ℚ)/(2^r*2^peak k j))]
  simp only [one_div, mul_inv]
  rw [← Finset.mul_sum]
  calc
    _ ≤ 4*((2:ℚ)^r)⁻¹*4 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by simpa only [one_div] using peak_inverse k)
          (by positivity)) (by norm_num)
    _ = _ := by ring

theorem forward_sum (r k : ℕ) :
    (∑ i : Fin (4*k), u r k i * 4^(i.val/4)) ≤ 4*2^r*4^k := by
  simp only [u, v, pow_add, mul_assoc]
  rw [block_sum (fun j => 2^r*(2^peak k j * 4^j)), ← mul_sum]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (peak_forward k))

end Singmaster.Prices
