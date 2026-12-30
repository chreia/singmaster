module

public import Pascal.Prices.Sums

/-!
# The four enlargements in each block
-/

@[expose] public section

namespace Singmaster.Prices

def coefficient (n : ℕ) : ℕ :=
  if n = 0 then 4 else if n = 1 then 6 else if n = 2 then 8 else 12

def exponent (K i : ℕ) : ℕ := coefficient (i%4) * (K*4^(i/4))

def w (K k : ℕ) (i : Fin (4*k+1)) : ℕ := exponent K i.val

def radius (K k : ℕ) (i : Fin (4*k+1)) : ℕ := 2^w K k i

def stepBits (K k : ℕ) (i : Fin (4*k)) : ℕ := 20*(K*4^(i.val/4))

theorem exponent_zero (K : ℕ) : exponent K 0 = 4*K := by simp [exponent, coefficient]
theorem exponent_last (K k : ℕ) : exponent K (4*k) = 4*(K*4^k) := by
  simp [exponent, coefficient]

theorem w_zero (K k : ℕ) : w K k 0 = 4*K := exponent_zero _
theorem w_last (K k : ℕ) : w K k (Fin.last _) = 4*(K*4^k) := exponent_last _ _

theorem exponent_step (K i : ℕ) :
    let S := K*4^(i/4)
    4*S ≤ exponent K i ∧
    exponent K i + 2*S ≤ exponent K (i+1) ∧
    exponent K (i+1) + 2*S ≤ 2*exponent K i ∧
    exponent K (i+1) ≤ 16*S := by
  intro S
  have hr : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  unfold exponent
  rw [Nat.add_mod i 1, Nat.add_div (a := i) (b := 1) (by decide : 0 < 4)]
  rcases hr with h|h|h|h
  all_goals
    norm_num [h, coefficient, pow_succ, S]
    repeat' apply And.intro
    all_goals linarith only [Nat.zero_le (K*4^(i/4))]

theorem exponent_mono (K : ℕ) : Monotone (exponent K) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (Nat.le_add_right _ _).trans (exponent_step K i).2.1

theorem w_le (K k : ℕ) (i : Fin (4*k+1)) : w K k i ≤ 4*(K*4^k) :=
  ((exponent_mono K) (Nat.le_of_lt_succ i.isLt)).trans_eq (exponent_last _ _)

theorem radius_dvd (K k : ℕ) (i : Fin (4*k+1)) :
    radius K k i ∣ 2^(4*(K*4^k)) :=
  Nat.pow_dvd_pow _ (w_le K k i)

theorem index_lt {k : ℕ} (i : Fin (4*k)) : i.val/4 < k := by omega

theorem v_bounds (r k : ℕ) (i : Fin (4*k)) :
    r ≤ v r k i ∧ v r k i ≤ r + k := by
  have := index_lt i
  unfold v peak
  omega

theorem v_middle (r R : ℕ) (i : Fin (4*(2*R))) : v r (2*R) i ≤ r+R := by
  unfold v peak
  omega

theorem u_pos (r k : ℕ) (i : Fin (4*k)) : 0 < u r k i := by
  unfold u
  positivity

theorem u_dvd {r k q : ℕ} (hd : 2^(r+k) ∣ q) (i : Fin (4*k)) : u r k i ∣ q :=
  (Nat.pow_dvd_pow _ (v_bounds r k i).2).trans hd

theorem v_allowed {r K A : ℕ} (hr : 0 < r) (hK : A+3*r ≤ K)
    {k : ℕ} (i : Fin (4*k)) : A+3*v r k i ≤ K*4^(i.val/4) := by
  let j := i.val/4
  have h : v r k i ≤ r*4^j := by
    have hj : j+1 ≤ 4^j := Nat.lt_pow_self (by decide)
    have hj' := Nat.mul_le_mul_left r hj
    rw [Nat.mul_succ] at hj'
    have hx : j ≤ r*j := Nat.le_mul_of_pos_left _ hr
    change r + min j (k-1-j) ≤ _
    omega
  have ha : A ≤ A*4^j := Nat.le_mul_of_pos_right _ (by positivity)
  change _ ≤ K*4^j
  exact (Nat.add_le_add ha (Nat.mul_le_mul_left _ h)).trans
    (by rw [← mul_assoc, ← add_mul]; exact Nat.mul_le_mul_right _ hK)

end Singmaster.Prices
