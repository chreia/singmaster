module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Prime divisors in a quotient interval

For a reduced ratio with denominator s, every common prime divides the
quotient of a first term by s. Taking out a factorial from this interval
bounds the product of the large primes even when the original interval
is nearly as long as its row.
-/

@[expose] public section

namespace Singmaster.Fractions

variable {x m s B p v : ℕ}

theorem choose_le_four_pow (hx : x ≤ B * m) : x.choose m ≤ (4 * B) ^ m := by
  have hk : m^m ≤ m.factorial * 4^m := by
    calc
      _ ≤ (m+m).descFactorial m := (Nat.pow_le_pow_left (by omega :
        m ≤ m+m+1-m) _).trans (Nat.pow_sub_le_descFactorial _ _)
      _ = m.factorial * (m+m).choose m := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ m.factorial * 2^(m+m) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = _ := by rw [← two_mul, pow_mul]; rfl
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ x^m := Nat.descFactorial_le_pow _ _
    _ ≤ (B * m)^m := Nat.pow_le_pow_left hx _
    _ = B^m * m^m := mul_pow _ _ _
    _ ≤ B^m * (m.factorial * 4^m) := Nat.mul_le_mul_left _ hk
    _ = _ := by rw [mul_pow]; ac_rfl

theorem prime_choose_of_window (hp : p.Prime) (hpm : m < p)
    (hv : v ≤ x) (hm : x < v + m) (hd : p ∣ v) : p ∣ x.choose m := by
  have h : p ∣ x.descFactorial m := by
    induction m with
    | zero => omega
    | succ k ih =>
      rw [Nat.descFactorial_succ]
      by_cases hx : x < v + k
      · exact dvd_mul_of_dvd_right (ih (by omega) hx) _
      · have he : x-k = v := by omega
        rw [he]
        exact dvd_mul_of_dvd_left hd _
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact (hp.dvd_mul.mp h).resolve_left (mt hp.dvd_factorial.mp hpm.not_ge)

theorem quotient_dvd (hs : 0 < s) (hp : p.Prime) (hpm : m/s+1 < p)
    (hv : v*s ≤ x) (hm : x < v*s + m) (hd : p ∣ v) :
    p ∣ (x/s).choose (m/s+1) := by
  have hb : m < (m/s+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (lt_add_one _)
  apply prime_choose_of_window hp hpm ((Nat.le_div_iff_mul_le hs).mpr hv) _ hd
  rw [Nat.div_lt_iff_lt_mul hs, add_mul]
  exact hm.trans (Nat.add_lt_add_left hb _)

theorem quotient_size (hs : 0 < s) (hx : x ≤ B*m) :
    (x/s).choose (m/s+1) ≤ (4*B)^(m/s+1) := by
  have hb : m < (m/s+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (lt_add_one _)
  apply choose_le_four_pow
  exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans
    (hx.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hb.le))) hs

theorem quotient_product (P : Finset ℕ) (hs : 0 < s) (hsm : s ≤ m)
    (hm : 2*m ≤ x) (hx : x ≤ B*m)
    (hw : ∀ p ∈ P, p.Prime ∧ 2*m < p ∧
      ∃ v : ℕ, v*s ≤ x ∧ x < v*s + m ∧ p ∣ v) :
    ∏ p ∈ P, p ≤ (4*B)^(m/s+1) := by
  have hb : m/s+1 ≤ x/s := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    rw [add_mul, one_mul]
    have ho := Nat.div_mul_le_self m s
    omega
  have hp := Nat.choose_pos hb
  refine (Nat.le_of_dvd hp ?_).trans (quotient_size hs hx)
  refine (Finset.prod_dvd_prod_of_subset P _ id ?_).trans
    (Nat.prod_primeFactors_dvd _)
  intro p h
  obtain ⟨hprime,hp₂,v,h1,h2,hd⟩ := hw p h
  have h3 : m/s+1 < p := by have := Nat.div_le_self m s; omega
  exact Nat.mem_primeFactors.mpr ⟨hprime, quotient_dvd hs hprime h3 h1 h2 hd,hp.ne'⟩

end Singmaster.Fractions
