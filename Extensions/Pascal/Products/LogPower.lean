module

public import Pascal.Products.Small
public import Pascal.Counts

/-!
# Polynomially bounded simulation moduli

A fixed power of the binary length of the common value is at most the
upper index when the lower index and its separation exponent are large.
A quadratic threshold suffices by grouping powers into blocks.
-/

@[expose] public section

namespace Singmaster.Products

variable {n m r b t p q e R a : ℕ}

def bits (t : ℕ) : ℕ := Nat.log2 t + 1

/-- An explicit threshold for absorbing the p-th power of a bit length. -/
def expThreshold (p : ℕ) : ℕ := 5*p^2

private theorem quadratic (hn : 5 ≤ n) : n * (n+1) ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    exact le_trans (show (n+1)*(n+1+1) ≤ n*(n+1)*2 by nlinarith)
      (Nat.mul_le_mul_right _ ih)

theorem pow_succ_le_two_pow (h : expThreshold p ≤ n) : (n+1)^p ≤ 2^n := by
  unfold expThreshold at h
  rcases Nat.eq_zero_or_pos p with rfl|hp
  · rw [pow_zero]
    exact Nat.one_le_pow _ _ (by decide)
  let u := n / p
  have hu : 5*p ≤ u := (Nat.le_div_iff_mul_le hp).mpr
    (by rw [mul_assoc, ← pow_two]; exact h)
  have hn : n+1 ≤ (u+1)*p := Nat.lt_mul_div_succ n hp |>.trans_eq (Nat.mul_comm _ _)
  have he : n+1 ≤ 2^u := by
    apply le_trans hn
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (show p ≤ u by omega)).trans (quadratic (by omega))
  apply (Nat.pow_le_pow_left he p).trans
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n p)

theorem bits_pow_le (hn : 2^(expThreshold p) ≤ n) : bits n ^ p ≤ n := by
  have hp : n ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hn).ne'
  exact (pow_succ_le_two_pow ((Nat.le_log2 hp).mpr hn)).trans
    ((Nat.le_log2 hp).mp le_rfl)

theorem bits_choose_le (h : Left t n m) : bits t ≤ m * bits n := by
  have hn : n ≠ 0 := (h.1.1.trans h.1.2.1).ne'
  have ht : t ≠ 0 := h.1.2.2 ▸ (Nat.choose_pos h.1.2.1.le).ne'
  have hx : n < 2^(bits n) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  have hu : t ≤ n^m := h.1.2.2 ▸ Nat.choose_le_pow n m
  have hl := hu.trans_lt (Nat.pow_lt_pow_left hx h.1.1.ne')
  rw [← Nat.pow_mul, Nat.mul_comm (bits n)] at hl
  exact (Nat.log2_lt ht).mpr hl

theorem bits_pow_le_row (h : Left t n m)
    (hm : 2^(expThreshold (2*p)) ≤ m) (hf : m^(2*p) ≤ n) :
    bits t ^ p ≤ n := by
  have hu := bits_pow_le (hm.trans h.1.2.1.le)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [pow_right_comm, ← Nat.pow_mul]
  apply (Nat.pow_le_pow_left (bits_choose_le h) _).trans
  rw [Nat.mul_pow, sq n]
  exact Nat.mul_le_mul hf hu

theorem modulus_bound (h : Left t n m) (hm : 2 ≤ m) (hR : R ≤ 2*m)
    (hq : q ≤ bits t ^ p) : R+q^2+1 ≤ bits t ^ (2*p+2) := by
  have hh : 3 ≤ bits t := by unfold bits; have := h.index_le_log2; omega
  have hl : R+1 ≤ 2*bits t := by unfold bits; have := h.index_le_log2; omega
  have hp : 0 < bits t ^ (2*p) := Nat.pow_pos (by omega)
  have hq' : q^2 ≤ bits t ^ (2*p) := by
    rw [Nat.mul_comm 2, Nat.pow_mul]
    exact Nat.pow_le_pow_left hq _
  have he : 2*bits t+1 ≤ bits t ^ 2 := by
    have hx := Nat.mul_le_mul_right (bits t) hh
    rw [sq]
    omega
  calc
    R+q^2+1 ≤ 2*bits t + bits t^(2*p) := by omega
    _ ≤ 2*bits t * bits t^(2*p) + bits t^(2*p) :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp) _
    _ = bits t^(2*p) * (2*bits t+1) := by ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ he

def helperExponent (p e a : ℕ) : ℕ := (2*p+2)*(4*e*a)

theorem helperBase_le_of_far (h : Left t n m) (w : Window n m b r)
    (hr : 2 ≤ r) (hR : R ≤ 2*m) (hq : q ≤ bits t ^ p)
    (hm : 2^(expThreshold (2*helperExponent p e a)) ≤ m)
    (hf : m^(2*helperExponent p e a) ≤ n) :
    helperBase R q e ^ a ≤ t := by
  apply w.helperBase_le h hr hR
  apply (Nat.pow_le_pow_left (modulus_bound h (hr.trans w.long) hR hq) _).trans
  rw [← Nat.pow_mul]
  exact bits_pow_le_row h hm hf

end Singmaster.Products
