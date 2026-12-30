module

public import Pascal.Fractions.Common
public import Pascal.Fractions.Small

/-!
# A rational line or a bound on the common divisor

Both alternatives have explicit constants. The larger row may reach
the product of the two lengths multiplied by the parameter K.
-/

@[expose] public section

namespace Singmaster.Fractions

open Finset

variable {K x y m u M B p i j d : ℕ}

def Near (K M x y : ℕ) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ r ≤ 6*s ∧ 0 < s ∧ s < K ∧
    r*x ≤ s*y + 6*s*M ∧ s*y ≤ r*x + s*M

theorem in_product (hp : p.Prime) (hm : m ≤ x) (hd : p ∣ x.descFactorial m) :
    ∃ i : ℕ, 0 < i ∧ i*p ≤ x ∧ x < i*p + m := by
  induction m with
  | zero => exact (hp.not_dvd_one (by simpa using hd)).elim
  | succ m ih =>
    rw [Nat.descFactorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · obtain ⟨i,hi⟩ := h
      rw [mul_comm] at hi
      exact ⟨i, (Nat.mul_pos_iff_of_pos_right hp.pos).mp (by omega), by omega, by omega⟩
    · obtain ⟨i,hi,h1,h2⟩ := ih (by omega) h
      exact ⟨i,hi,h1,by omega⟩

theorem in_choose (hp : p.Prime) (hm : m ≤ x) (hd : p ∣ x.choose m) :
    ∃ i : ℕ, 0 < i ∧ i*p ≤ x ∧ x < i*p + m := by
  apply in_product hp hm
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right hd _

theorem near_of_den (hm : 2*m ≤ x) (hy : y ≤ 3*x) (hu : m ≤ M)
    (hi : 0 < i) (hj : 0 < j) (hp : 0 < p)
    (h₁ : i*p ≤ x) (h₂ : x < i*p + m)
    (h₃ : j*p ≤ y) (h₄ : y < j*p + M)
    (hd : ((j : ℚ) / i).den < K) : Near K M x y := by
  let q := (j : ℚ) / i
  let r := q.num.toNat
  let s := q.den
  have hs : 0 < s := q.den_pos
  have hr : 0 < q.num := Rat.num_pos.mpr (by unfold q; positivity)
  have he : (r : ℚ) = q * s := by
    rw [show s = q.den from rfl, q.mul_den_eq_num]
    exact_mod_cast Int.toNat_of_nonneg hr.le
  have hrel : r * (i*p) = s * (j*p) := by
    suffices (r : ℚ) * (i*p) = s * (j*p) from by exact_mod_cast this
    rw [he]
    unfold q
    field_simp
  have hv : 0 < i*p := Nat.mul_pos hi hp
  have h6 : r ≤ 6*s := by
    apply Nat.le_of_mul_le_mul_right _ hv
    rw [hrel, Nat.mul_comm 6 s, mul_assoc]
    apply Nat.mul_le_mul_left
    omega
  refine ⟨r, s, by unfold r; omega, h6, hs, hd, ?_, ?_⟩
  · refine (Nat.mul_le_mul_left r h₂.le).trans ?_
    rw [mul_add, hrel]
    exact Nat.add_le_add (Nat.mul_le_mul_left s h₃) (Nat.mul_le_mul h6 hu)
  · refine (Nat.mul_le_mul_left s h₄.le).trans ?_
    rw [mul_add, ← hrel]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left r h₁) _

theorem prime_product_of_far (P : Finset ℕ) (hK : 2 ≤ K) (hm : 0 < m)
    (hx : 2*m ≤ x) (hy : y ≤ 3*x) (hu : m ≤ M) (hb : x ≤ B*m)
    (hscale : x ≤ K*M*m) (hfar : ¬Near K M x y)
    (hw : ∀ p ∈ P, p.Prime ∧ K*M < p ∧
      p ∣ x.descFactorial m ∧ p ∣ y.descFactorial u)
    (huy : u ≤ y) (huM : u ≤ M) :
    (∏ p ∈ P, p)^K ≤ (4*B)^(16*m) := by
  apply common_primes P hK hm hx hy hu hb hscale
  intro p hp
  obtain ⟨hpr,hl,hd,he⟩ := hw p hp
  obtain ⟨i,hi,h1,h2⟩ := in_product hpr (by omega) hd
  obtain ⟨j,hj,h3,h4⟩ := in_product hpr huy he
  have h5 := h4.trans_le (Nat.add_le_add_left huM _)
  exact ⟨hpr,hl,i,j,hi,h1,h2,h3,h5, le_of_not_gt
    (fun h => hfar (near_of_den hx hy hu hi hj hpr.pos h1 h2 h3 h5 h))⟩

theorem common_divisor_bound (hK : 2 ≤ K) (hm : 0 < m)
    (hx : 2*m ≤ x) (hy : y ≤ 3*x) (hu : m ≤ M) (hb : x ≤ B*m)
    (hscale : x ≤ K*M*m) (hfar : ¬Near K M x y)
    (huy : u ≤ y) (huM : u ≤ M)
    (hd : 0 < d) (h₁ : d ∣ x.choose m) (h₂ : d ∣ y.descFactorial u) :
    d ^ K ≤ 2 ^ (12*K^2*M) * (4*B) ^ (16*m) := by
  have hs : x ≤ (K*M)^2 :=
    hscale.trans (by
      rw [sq]
      exact Nat.mul_le_mul_left _ (hu.trans (Nat.le_mul_of_pos_left _ (by omega))))
  have h := large_prime_part (by omega) (by omega) hs hd h₁
  refine (Nat.pow_le_pow_left h K).trans ?_
  rw [mul_pow, ← pow_mul, show 12*(K*M)*K = 12*K^2*M by ring]
  apply Nat.mul_le_mul_left
  refine prime_product_of_far _ hK hm hx hy hu hb hscale hfar ?_ huy huM
  intro p hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp h1
  refine ⟨hpr,lt_of_not_ge h2,?_,hdiv.trans h₂⟩
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right (hdiv.trans h₁) _

/-- A large common factor of two binomial coefficients forces their rows
to lie close to a rational line of small denominator. -/
theorem gcd_bound (hK : 2 ≤ K) (hm : 0 < m)
    (hx : 2*m ≤ x) (hy : y ≤ 3*x) (hu : m ≤ M) (hb : x ≤ B*m)
    (hscale : x ≤ K*M*m) (hfar : ¬Near K M x y) (huy : u ≤ y) (huM : u ≤ M) :
    (Nat.gcd (x.choose m) (y.choose u)) ^ K ≤
      2 ^ (12*K^2*M) * (4*B) ^ (16*m) := by
  refine common_divisor_bound hK hm hx hy hu hb hscale hfar huy huM
    (Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega))) (Nat.gcd_dvd_left _ _) ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

end Singmaster.Fractions

#print axioms Singmaster.Fractions.gcd_bound
