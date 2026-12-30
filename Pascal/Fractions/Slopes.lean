module

public import Pascal.Fractions.Gcd

/-!
# Large common factors force a rational approximation

These estimates work with powers in the natural numbers. The same
argument covers a single matching interval or two matching intervals.
-/

@[expose] public section

namespace Singmaster.Fractions

variable {x y z m u v M t A d : ℕ}

theorem lower_choose (hA : 0 < A) (h : A*m ≤ x) : A^m ≤ x.choose m := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ] at h
    cases x with
    | zero => omega
    | succ x =>
      apply Nat.le_of_mul_le_mul_right _ (show 0 < m+1 by omega)
      calc
        A^(m+1)*(m+1) = (A*m+A)*A^m := by rw [pow_succ]; ring
        _ ≤ (x+1)*x.choose m := Nat.mul_le_mul h (ih (by omega))
        _ = _ := Nat.add_one_mul_choose_eq _ _

theorem choose_power (hm : 0 < m) (hx : 8*m ≤ x) :
    (4*(x/m+1))^m ≤ (x.choose m)^2 := by
  have ha : 8 ≤ x/m := (Nat.le_div_iff_mul_le hm).mpr hx
  have hc : 4*(x/m+1) ≤ (x/m)^2 := by
    rw [sq]
    have := Nat.mul_le_mul_right (x/m) ha
    omega
  exact (Nat.pow_le_pow_left hc m).trans (by
    rw [← pow_mul, Nat.mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left (lower_choose (by omega) (Nat.div_mul_le_self x m)) _)

theorem small_of_far (hm : 0 < m) (hx : 8*m ≤ x) (hy : y ≤ 3*x) (hu : m ≤ M)
    (hscale : x ≤ 128*M*m) (hfar : ¬Near 128 M x y) (huy : u ≤ y) (huM : u ≤ M)
    (ht : 2^(8192*M) ≤ x.choose m)
    (hd : 0 < d) (h₁ : d ∣ x.choose m) (h₂ : d ∣ y.descFactorial u) :
    d^128 ≤ (x.choose m)^56 := by
  have hb : x ≤ (x/m+1)*m := ((Nat.div_lt_iff_lt_mul hm).mp (lt_add_one _)).le
  refine (common_divisor_bound (by decide) hm (by omega) hy hu hb hscale
    hfar huy huM hd h₁ h₂).trans ?_
  have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left ht 24)
    (Nat.pow_le_pow_left (choose_power hm hx) 16)
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add] at h₃
  rwa [show 12*128^2*M = 8192*M*24 by ring, Nat.mul_comm 16]

theorem near_either (hm : 0 < m) (hx : 8*m ≤ x) (hu : m ≤ M)
    (hscale : x ≤ 128*M*m) (ht : 2^(8192*M) ≤ x.choose m)
    (hy : y ≤ 3*x) (huy : u ≤ y) (huM : u ≤ M)
    (hz : z ≤ 3*x) (hvz : v ≤ z) (hvM : v ≤ M)
    (h : x.choose m ∣ y.descFactorial u * z.descFactorial v) :
    Near 128 M x y ∨ Near 128 M x z := by
  by_contra! hf
  obtain ⟨i,j,hi,hj,hij⟩ := Nat.dvd_mul.mp h
  have ht1 : 1 < x.choose m := (Nat.one_lt_pow (by omega : 8192*M ≠ 0)
    (by decide : 1 < (2:ℕ))).trans_le ht
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun hi => by rw [hi,zero_mul] at hij; omega
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun hj => by rw [hj,mul_zero] at hij; omega
  have p := small_of_far hm hx hy hu hscale hf.1 huy huM ht hi0
    ⟨j, hij.symm⟩ hi
  have q := small_of_far hm hx hz hu hscale hf.2 hvz hvM ht hj0
    ⟨i, by rw [mul_comm, hij]⟩ hj
  have r := Nat.mul_le_mul p q
  rw [← mul_pow, hij, ← pow_add] at r
  exact (Nat.pow_lt_pow_right ht1 (by decide : 56+56 < 128)).not_ge r

theorem scale_down {e f : ℕ} (he : e ≤ f) (h : 2^f*m ≤ x) : 2^e*m ≤ x :=
  (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) he)).trans h

theorem near_of_equal (hm : 0 < m) (hu : m ≤ M) (hy : y ≤ x)
    (hyM : 2^8192*M ≤ y) (hscale : x ≤ 128*M*m)
    (h : x.choose m = y.choose M) : Near 128 M x y := by
  have huM := scale_down (by decide : 3 ≤ 8192) hyM
  change 8*M ≤ y at huM
  have ht : 2^(8192*M) ≤ x.choose m := by
    rw [h,pow_mul]
    exact lower_choose (by positivity) hyM
  have hd : x.choose m ∣ y.descFactorial M * y.descFactorial M := by
    rw [h,Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact (or_self _).mp (near_either hm (by omega) hu hscale ht (by omega)
    (by omega) le_rfl (by omega) (by omega) le_rfl hd)
