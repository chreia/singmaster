module

public import Pascal.Hermite.Cardinal

/-!
# Coefficient growth of the truncated reciprocal

A geometric series with slope of size at most M contributes at most
a factor two to the coefficient envelope with ratio 2M. This avoids
charging the truncation length for every individual factor.
-/

@[expose] public section

namespace Singmaster.Hermite

open Singmaster.Products Polynomial Finset

variable {m j M b ν : ℕ} {f : ℤ[X]}

def Growth (M b : ℕ) (f : ℤ[X]) : Prop :=
  ∀ k, (f.coeff k).natAbs ≤ 2^b * (2*M)^k

namespace Growth

theorem one (M : ℕ) : Growth M 0 1 := by
  intro k
  by_cases hk : k = 0
  · simp [hk]
  simp [coeff_one, hk]

private theorem geom (k : ℕ) : (∑ i ∈ range k, 2^i : ℕ) ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

private theorem coeff_series_le {a : ℤ} (ha : a.natAbs ≤ M) (ν k : ℕ) :
    ((series a ν).coeff k).natAbs ≤ M^k := by
  rw [coeff_series]
  split
  · rw [Int.natAbs_pow, Int.natAbs_neg]
    exact Nat.pow_le_pow_left ha _
  · exact Nat.zero_le _

theorem extend (hf : Growth M b f) {a : ℤ} (ha : a.natAbs ≤ M) (ν : ℕ) :
    Growth M (b+1) (f*series a ν) := by
  intro k
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => f.coeff i * (series a ν).coeff j)]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range k.succ, 2^b * M^k * 2^i := by
      apply Finset.sum_le_sum
      intro i hi
      have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Int.natAbs_mul]
      refine (Nat.mul_le_mul (hf i) (coeff_series_le ha ν (k-i))).trans_eq ?_
      rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le hik]
      ac_rfl
    _ ≤ 2^b * M^k * 2^k.succ := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (geom _)
    _ = _ := by rw [pow_succ, pow_succ, mul_pow]; ring

theorem block (hf : Growth M b f) (s : Finset ℕ) {a : ℕ → ℤ}
    (ha : ∀ i, (a i).natAbs ≤ M) (ν : ℕ) :
    Growth M (b+s.card) (f * ∏ i ∈ s, series (a i) ν) := by
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, ← add_assoc, mul_left_comm,
      mul_comm (series (a i) ν)]
    exact ih.extend (ha i) ν

theorem inverse_bound (m j ν : ℕ) : Growth m.factorial (m*ν) (inverse m j ν) := by
  let s := (range m).erase j
  have h (r : ℕ) : Growth m.factorial (s.card*r)
      ((∏ i ∈ s, series (slope m j i) ν)^r) := by
    induction r with
    | zero => rw [mul_zero, pow_zero]; exact one _
    | succ r ih => rw [pow_succ, Nat.mul_succ]; exact ih.block s (slope_le m j) _
  have hc : s.card ≤ m := (Finset.card_le_card (Finset.erase_subset j _)).trans_eq
    (Finset.card_range m)
  exact fun k => (h ν k).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hc)))

theorem localData_bound (m j ν h : ℕ) :
    Growth m.factorial (m*ν) (localData m j ν h) := by
  intro k
  rw [localData, mul_pow, ← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split
  next hhk =>
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hh : m.factorial^h ≤ (2*m.factorial)^h :=
      Nat.pow_le_pow_left (by omega) _
    refine (Nat.mul_le_mul hh (inverse_bound m j ν (k-h))).trans_eq ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hhk]
  next => simp

theorem lower_bound (hf : Growth M b f) (hk : j < ν) :
    (f.coeff j * (M : ℤ)^(ν-j)).natAbs ≤ 2^(b+ν) * M^ν := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.mul_le_mul_right _ (hf j)).trans ?_
  rw [mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le hk.le, ← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Growth
end Singmaster.Hermite
