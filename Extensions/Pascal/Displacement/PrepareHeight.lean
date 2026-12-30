module

public import Pascal.Displacement.Ordinary
public import Pascal.Products.Binary

/-!
# Binary length of a common mixed product

For d = a+b the common integer lies between y^d and (2y)^d.
An extra bit for the factor two is included in the power estimate.
-/

@[expose] public section

namespace Singmaster.Displacement

open Products

variable {a b x y p A M q w v : ℕ}

theorem W_upper (hd : a+b ≤ y) : W a b y ≤ (2*y)^(a+b) :=
  (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)

theorem bits_W_lower (a b : ℕ) (hy : 4 ≤ y) : 2*(a+b) < bits (W a b y) := by
  apply Nat.lt_succ_of_le
  apply (Nat.le_log2 (W_pos a b y).ne').mpr
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hy _).trans (W_lower _ _ _)

theorem bits_W_upper (h : 0 < a+b) (hd : a+b ≤ y) :
    bits (W a b y) ≤ (a+b)*(bits y+1) := by
  have hy : 2*y < 2^(bits y+1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (lt_two_pow_bits (h.trans_le hd)) (by decide)
  have hu := (W_upper hd).trans_lt (Nat.pow_lt_pow_left hy h.ne')
  rw [← pow_mul,Nat.mul_comm (bits y+1)] at hu
  exact (Nat.log2_lt (W_pos _ _ _).ne').mpr hu

private theorem quadratic {n : ℕ} (hn : 5 ≤ n) : n*(n+1) ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    exact le_trans (show (n+1)*(n+1+1) ≤ n*(n+1)*2 by nlinarith)
      (Nat.mul_le_mul_right _ ih)

/-- The extra bit in the upper bound fits the same quadratic threshold. -/
private theorem power_cap {n : ℕ} (h : 5*p^2 ≤ n) : (n+2)^p ≤ 2^n := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [pow_zero]
    exact Nat.one_le_pow _ _ (by decide)
  let u := n/p
  have hu : 5*p ≤ u := (Nat.le_div_iff_mul_le hp).mpr
    (by rw [Nat.mul_assoc,← pow_two]; exact h)
  have hn : n+1 ≤ (u+1)*p := (Nat.lt_mul_div_succ n hp).trans_eq (Nat.mul_comm _ _)
  have he : n+2 ≤ 2^u := by
    calc
      _ ≤ (u+1)*(p+1) := by rw [Nat.mul_succ]; omega
      _ ≤ (u+1)*u := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2^u := by rw [Nat.mul_comm]; exact quadratic (by omega)
  apply (Nat.pow_le_pow_left he p).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

theorem bits_W_power (hd : 2 ≤ a+b) (hy : a+b ≤ y)
    (hp : 5*(2*p)^2 ≤ A) (hf : (a+b)^A ≤ y) :
    bits (W a b y)^p ≤ y := by
  have hy₀ : 0 < y := by omega
  have hl : A ≤ Nat.log2 y :=
    (Nat.le_log2 hy₀.ne').mpr ((Nat.pow_le_pow_left hd _).trans hf)
  have hq : 2*p ≤ A := (Nat.le_self_pow (by decide : 2 ≠ 0) (2*p)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 5)).trans hp)
  have h₁ : (a+b)^(2*p) ≤ y := (Nat.pow_le_pow_right (by omega) hq).trans hf
  have h₂ : (bits y+1)^(2*p) ≤ y :=
    (power_cap (hp.trans hl)).trans ((Nat.le_log2 hy₀.ne').mp le_rfl)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [pow_right_comm,← pow_mul]
  apply (Nat.pow_le_pow_left (bits_W_upper (by omega) hy) _).trans
  rw [mul_pow,sq y]
  exact Nat.mul_le_mul h₁ h₂

private theorem modulus_bound {B : ℕ} (hB : 3 ≤ B) (hM : M ≤ B) (hq : q ≤ B^12) :
    M+q^2+1 ≤ B^26 := by
  have hq' : q^2 ≤ B^24 := by rw [show 24 = 12*2 by decide,pow_mul]; exact Nat.pow_le_pow_left hq _
  have hl : B ≤ B^24 := Nat.le_self_pow (by decide) _
  have ht : 3 ≤ B^2 := hB.trans (Nat.le_self_pow (by decide) _)
  rw [show 26 = 24+2 by decide,pow_add]
  exact le_trans (show M+q^2+1 ≤ B^24*3 by omega) (Nat.mul_le_mul_left _ ht)

/-- All helper moduli through the twelfth power of the bit length are
covered by a single polynomial separation condition. -/
theorem helper_height (hd : 4 ≤ a+b) (hy : a+b ≤ y) (hM : M ≤ 2*(a+b))
    (hq : q ≤ bits (W a b y)^12)
    (hp : 5*(helperExponent 12 w v)^2 ≤ A) (hf : (a+b)^A ≤ y) :
    helperBase M q w ^ v ≤ W a b y := by
  have hl := bits_W_lower a b (hd.trans hy)
  have hb := modulus_bound (by omega : 3 ≤ bits (W a b y)) (by omega : M ≤ bits (W a b y)) hq
  let p := 26*(2*w*v)
  have he : 2*p = helperExponent 12 w v := by unfold p helperExponent; ring
  have h₁ : bits (W a b y)^p ≤ y := bits_W_power (by omega) hy (by rw [he]; exact hp) hf
  have h₂ : (M+q^2+1)^(2*w*v) ≤ y :=
    (Nat.pow_le_pow_left hb _).trans (by rw [← pow_mul]; exact h₁)
  rw [helperBase,← pow_mul]
  apply le_trans _ (W_lower a b y)
  apply le_trans _ (Nat.pow_le_pow_left h₂ (a+b))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  exact (Nat.mul_le_mul_right v (Nat.mul_le_mul_right w hM)).trans_eq (by ring)

end Singmaster.Displacement
