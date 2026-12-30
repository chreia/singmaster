module

public import Pascal.Basic

@[expose] public section

namespace Singmaster

/-- Compare the power of a sparse row with the square of its binomial coefficient. -/
theorem Left.power_bound {t n k : ℕ} (h : Left t n k) (hk : 4 ≤ k)
    (hkn : k ^ 5 < n) : n ^ k ≤ t ^ 2 := by
  have hside := h.2
  have hd : n ^ k ≤ (2 * k) ^ k * t := by
    calc
      _ ≤ (2 * (n + 1 - k)) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 2 ^ k * (n + 1 - k) ^ k := Nat.mul_pow _ _ _
      _ ≤ 2 ^ k * n.descFactorial k :=
        Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n k)
      _ ≤ 2 ^ k * (k ^ k * t) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, h.1.2.2]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow k))
      _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hcube : 4 ≤ k ^ 3 :=
    (show 4 ≤ 4 ^ 3 by decide).trans (Nat.pow_le_pow_left hk 3)
  have hs : (2 * k) ^ 2 ≤ n := by
    calc
      _ = 4 * k ^ 2 := Nat.mul_pow 2 k 2
      _ ≤ k ^ 3 * k ^ 2 := Nat.mul_le_mul_right _ hcube
      _ = k ^ 5 := (Nat.pow_add k 3 2).symm
      _ ≤ n := hkn.le
  have hp : 0 < n := h.1.1.trans h.1.2.1
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < n ^ k from Nat.pow_pos hp)
  calc
    _ ≤ ((2 * k) ^ k * t) * ((2 * k) ^ k * t) := Nat.mul_le_mul hd hd
    _ = t ^ 2 * (((2 * k) ^ 2) ^ k) := by
      rw [Nat.pow_right_comm (2 * k) 2 k]
      simp only [Nat.pow_two]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs k)

/-- The common value supplies the fourth-power bound for both rows at once. -/
theorem allocation_power_bound {t n k N m : ℕ} (h : Left t n k) (h' : Left t N m)
    (hk : 4 ≤ k) (hkm : k < m) (hkn : k ^ 5 < n) (hmN : m ^ 5 < N) :
    n ^ 4 * max (n ^ k) (N ^ m) ≤ t ^ 4 := by
  have h₁ := h.power_bound hk hkn
  have h₂ := h'.power_bound (hk.trans hkm.le) hmN
  have hp : 0 < n := h.1.1.trans h.1.2.1
  calc
    _ ≤ t ^ 2 * t ^ 2 :=
      Nat.mul_le_mul ((Nat.pow_le_pow_right hp hk).trans h₁) (max_le h₁ h₂)
    _ = _ := (Nat.pow_add t 2 2).symm

end Singmaster
