module

public import Pascal.Basic

@[expose] public section

namespace Singmaster

/-- Each increment along column `k` is bounded by the last one. -/
private theorem pascal_bound (N D : ℕ) {k : ℕ} (hk : 0 < k) :
    (N + D).choose k ≤ N.choose k + D * (N + D - 1).choose (k - 1) := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Nat.succ_sub_one, Nat.choose_succ_left _ _ hk, Nat.succ_mul]
    have h := Nat.mul_le_mul_left d
      (Nat.choose_le_choose (k - 1) (Nat.sub_le (N + d) 1))
    omega

/-- The last increment is a fraction `k / (N + D)` of the final coefficient. -/
private theorem short_shift {N D k : ℕ} (hk : 0 < k) (hkn : k ≤ N)
    (hD : 2 * D * k < N + D) : (N + D).choose k < 2 * N.choose k := by
  have hpos : 0 < (N + D).choose k := Nat.choose_pos (by omega)
  have hid := Nat.add_one_mul_choose_eq (N + D - 1) (k - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ N + D by omega), Nat.sub_add_cancel hk] at hid
  have hprod : 2 * (D * (N + D - 1).choose (k - 1)) * (N + D) <
      (N + D).choose k * (N + D) := by
    calc
      _ = (2 * D) * ((N + D) * (N + D - 1).choose (k - 1)) := by ac_rfl
      _ = (2 * D * k) * (N + D).choose k := by rw [hid]; ac_rfl
      _ < (N + D) * (N + D).choose k := Nat.mul_lt_mul_of_pos_right hD hpos
      _ = _ := Nat.mul_comm _ _
  have hsmall := Nat.lt_of_mul_lt_mul_right hprod
  have hpascal := pascal_bound N D hk
  omega

private theorem monotone_left {N k m : ℕ} (hkm : k ≤ m) (hm : 2 * m ≤ N) :
    N.choose k ≤ N.choose m := by
  induction hkm using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (show j < N / 2 by omega)).trans ih

/-- One step toward the centre at least doubles the coefficient in this range. -/
private theorem double_bound {N k m : ℕ} (hkm : k < m) (hm : 2 * m ≤ N)
    (hN : 3 * (k + 1) ≤ N) : 2 * N.choose k ≤ N.choose m := by
  refine le_trans ?_ (monotone_left (show k + 1 ≤ m from hkm) hm)
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < k + 1 from Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq]
  calc
    _ = N.choose k * (2 * (k + 1)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Above the square threshold, shifting the row by half the larger
column index still leaves the two binomial coefficients distinct. -/
theorem row_gap_square {t n k N m D : ℕ} (hk : Left t n k) (hm : Left t N m)
    (hkm : k < m) (hm₀ : 4 ≤ m) (hN : m^2 < N) (hd : 2*D ≤ m) :
    N + D < n := by
  have h₁ : 2*D*k ≤ m^2 := (Nat.mul_le_mul hd hkm.le).trans_eq (Nat.pow_two _).symm
  have h₂ : 3*m ≤ m^2 :=
    (Nat.mul_le_mul_right _ (show 3 ≤ m by omega)).trans_eq (Nat.pow_two _).symm
  have hD : 2*D*k < N+D := by omega
  have hshift := short_shift hk.1.1 (show k ≤ N by omega) hD
  have hdouble := double_bound hkm hm.2 (by omega)
  have heq : N.choose m = n.choose k := hm.1.2.2.trans hk.1.2.2.symm
  exact lt_of_not_ge fun h =>
    (hshift.trans_le hdouble).not_ge (heq.le.trans (Nat.choose_le_choose k h))

/-- Equal coefficients with different short lower indices have separated rows. -/
theorem row_gap {t M n k N m : ℕ} (hk : Left t n k) (hm : Left t N m)
    (hkm : k < m) (hmM : m ≤ M) (hM : 4 ≤ M) (hN : M ^ 5 < N) :
    N + 2 * M ^ 2 < n := by
  have hsq : 4 ≤ M ^ 2 :=
    (show 4 ≤ 4 ^ 2 by decide).trans (Nat.pow_le_pow_left hM 2)
  have hbig : 2 * (2 * M ^ 2) * M < N := by
    calc
      _ = 4 * M ^ 3 := by
        rw [← Nat.mul_assoc 2 2, Nat.mul_assoc, ← Nat.pow_succ]
      _ ≤ M ^ 2 * M ^ 3 := Nat.mul_le_mul_right _ hsq
      _ = M ^ 5 := (Nat.pow_add M 2 3).symm
      _ < N := hN
  have htriple : 3 * M < N :=
    (Nat.mul_le_mul_right M (show 3 ≤ 2 * (2 * M ^ 2) by omega)).trans_lt hbig
  have hD : 2 * (2 * M ^ 2) * k < N + 2 * M ^ 2 :=
    ((Nat.mul_le_mul_left _ (show k ≤ M by omega)).trans_lt hbig).trans_le
      (Nat.le_add_right _ _)
  have hshift := short_shift hk.1.1 (show k ≤ N by omega) hD
  have hdouble := double_bound hkm hm.2 (by omega)
  have heq : N.choose m = n.choose k := hm.1.2.2.trans hk.1.2.2.symm
  exact lt_of_not_ge fun h =>
    (hshift.trans_le hdouble).not_ge (heq.le.trans (Nat.choose_le_choose k h))

end Singmaster
