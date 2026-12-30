module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A uniform logarithmic estimate for binomial coefficients

In the binomial expansion of `(k + (n-k))^n`, the term of index `k` is largest.
Its logarithm differs from the logarithm of the sum by at most `log (n+1)`.
-/

@[expose] public section

namespace Singmaster.FibFamily

open Real

private def term (n k j : ℕ) : ℕ := k ^ j * (n-k) ^ (n-j) * n.choose j

private theorem term_step {n k j : ℕ} (hj : j < n) :
    term n k (j+1) * ((j+1) * (n-k)) = term n k j * ((n-j) * k) := by
  unfold term
  calc
    _ = k ^ j * k * ((n-k) ^ (n-(j+1)) * (n-k)) *
          (n.choose (j+1) * (j+1)) := by rw [pow_succ k]; ring
    _ = _ := by
      rw [← pow_succ (n-k), show n-(j+1)+1 = n-j by omega, Nat.choose_succ_right_eq]
      ring

private theorem term_max {n k : ℕ} (h : k < n) (j : ℕ) (hj : j ≤ n) :
    term n k j ≤ term n k k := by
  have hd : 0 < n-k := by omega
  rcases le_total j k with hjk | hkj
  · suffices ∀ a, j ≤ a → a ≤ k → term n k j ≤ term n k a from this k hjk le_rfl
    intro a hja
    induction a, hja using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ a hja ih =>
      intro hak
      have hh : (a+1) * (n-k) ≤ (n-a) * k := by
        rw [Nat.mul_comm (n-a)]
        exact Nat.mul_le_mul hak (by omega)
      refine (ih (by omega)).trans (Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos
        (Nat.succ_pos a) hd))
      rw [term_step (by omega : a < n)]
      exact Nat.mul_le_mul_left _ hh
  · induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hkj ih =>
      have hh : (n-j) * k ≤ (j+1) * (n-k) := by
        rw [Nat.mul_comm (n-j)]
        exact Nat.mul_le_mul (by omega) (by omega)
      refine le_trans (Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.succ_pos j) hd))
        (ih (by omega))
      rw [term_step (by omega : j < n)]
      exact Nat.mul_le_mul_left _ hh

private theorem term_bounds {n k : ℕ} (h : k < n) :
    term n k k ≤ n ^ n ∧ n ^ n ≤ (n+1) * term n k k := by
  have hs : n ^ n = ∑ j ∈ Finset.range (n+1), term n k j := by
    conv => lhs; lhs; rw [show n = k + (n-k) by omega]
    simp [add_pow, term]
  rw [hs]
  constructor
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · simpa using Finset.sum_le_card_nsmul (Finset.range (n+1)) (term n k) (term n k k)
      (fun j hj => term_max h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

/-- The entropy term for a row of size `x` split into parts `y` and `z`. -/
noncomputable def entropy (x y z : ℝ) : ℝ :=
  y * log (x / y) + z * log (x / z)

theorem entropy_scale (x y z : ℝ) {a : ℝ} (ha : a ≠ 0) :
    entropy x y z / a = entropy (x/a) (y/a) (z/a) := by
  unfold entropy
  rw [div_div_div_cancel_right₀ ha, div_div_div_cancel_right₀ ha]
  ring

/-- The logarithmic error bound is uniform over the interior of Pascal's triangle. -/
theorem log_choose_bounds {n k : ℕ} (hk : 0 < k) (h : k < n) :
    entropy n k (n-k : ℕ) - log (n+1 : ℝ) ≤ log (n.choose k) ∧
      log (n.choose k) ≤ entropy n k (n-k : ℕ) := by
  have hn : 0 < n := hk.trans h
  have hd : 0 < n-k := by omega
  have hc : 0 < n.choose k := Nat.choose_pos h.le
  have hb := term_bounds h
  unfold term at hb
  have hb' : (k:ℝ)^k * ((n-k:ℕ):ℝ)^(n-k) * (n.choose k:ℝ) ≤ (n:ℝ)^n ∧
      (n:ℝ)^n ≤ (n+1:ℝ) * ((k:ℝ)^k * ((n-k:ℕ):ℝ)^(n-k) * (n.choose k:ℝ)) :=
    by exact_mod_cast hb
  have ht := Real.log_le_log (by positivity) hb'.1
  have hu := Real.log_le_log (by positivity) hb'.2
  rw [Real.log_mul (by positivity) (by positivity)] at hu
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at ht hu
  unfold entropy
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  have he : (n:ℝ) * log n = ((k:ℝ) + (↑(n-k:ℕ):ℝ)) * log n := by
    rw [Nat.cast_sub h.le, add_sub_cancel]
  rw [he] at ht hu
  constructor <;> linarith

end Singmaster.FibFamily
