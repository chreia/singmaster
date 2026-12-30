module

public import Pascal.Products.Basic
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Products at a pair of roots

Deleting one factor in each row gives a cross-product identity in any
commutative ring. In prime characteristic the same center equation holds
after a Frobenius power on each coordinate with nilpotent increments.
-/

@[expose] public section

namespace Singmaster.Products

variable {R S : Type*} [CommRing R] [CommRing S]
variable {g M N j k p s : ℕ}

/-- The product over all the other roots of the M-term polynomial. -/
def Q (M j : ℕ) (x : R) : R :=
  ∏ i ∈ (Finset.range M).erase j, (x - (i : R))

theorem P_split (hj : j < M) (x : R) : P M x = (x - (j : R)) * Q M j x :=
  (Finset.mul_prod_erase _ (fun i : ℕ => x - (i : R)) (Finset.mem_range.mpr hj)).symm

theorem P_root (R : Type*) [CommRing R] (hj : j < M) : P M (j : R) = 0 := by
  rw [P_split hj, sub_self, zero_mul]

theorem Q_root_ne_zero [IsDomain R] (hj : j < M)
    (hinj : ∀ i < M, ∀ k < M, (i : R) = k → i = k) :
    Q M j (j : R) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
  exact sub_ne_zero.mpr fun e => hne (hinj i (Finset.mem_range.mp him) j hj e.symm)

theorem map_P (f : R →+* S) (M : ℕ) (x : R) : f (P M x) = P M (f x) := by
  simp only [P, map_prod, map_sub, map_natCast]

theorem map_Q (f : R →+* S) (M j : ℕ) (x : R) : f (Q M j x) = Q M j (f x) := by
  simp only [Q, map_prod, map_sub, map_natCast]

/-- Split the four-coordinate identity at an arbitrary pair of roots. -/
theorem split_cross_mul {u v x y : R} (hj : j < M) (hk : k < N)
    (he : u * P N y = v * P M x) :
    (u * Q N k y) * (y - k) = (x - j) * (v * Q M j x) := by
  rw [P_split hj, P_split hk] at he
  calc
    _ = u * ((y - k) * Q N k y) := by ac_rfl
    _ = v * ((x - j) * Q M j x) := he
    _ = _ := by ac_rfl

/-- This is the identity B W = G A at every integral center. -/
theorem Center.root_pair (c : Center g M) (d : Center g N) (hj : j < M) (hk : k < N) :
    ((c.v : R) * Q N k (d.x : R)) * (d.x - (k : R)) =
      (c.x - (j : R)) * ((d.v : R) * Q M j (c.x : R)) :=
  split_cross_mul hj hk (c.cross_mul d)

section Frobenius

variable [Fact p.Prime] [CharP R p]

theorem P_frobenius (M : ℕ) (x : R) (s : ℕ) :
    P M (x ^ p ^ s) = P M x ^ p ^ s :=
  (map_P (iterateFrobenius R p s) M x).symm

theorem Q_frobenius (M j : ℕ) (x : R) (s : ℕ) :
    Q M j (x ^ p ^ s) = Q M j x ^ p ^ s :=
  (map_Q (iterateFrobenius R p s) M j x).symm

theorem pow_eq_center {x : R} {n : ℕ} (h : (x - (n : R)) ^ p ^ s = 0) :
    x ^ p ^ s = (n : R) := by
  rw [sub_pow_char_pow] at h
  exact (sub_eq_zero.mp h).trans (map_natCast (iterateFrobenius R p s) n)

/-- In a truncated jet ring, increments of sufficiently high power vanish. -/
theorem Center.cross_mul_jet (c : Center g M) (d : Center g N) {x y u v : R}
    (hx : (x - (c.x : R)) ^ p ^ s = 0) (hy : (y - (d.x : R)) ^ p ^ s = 0)
    (hu : (u - (c.v : R)) ^ p ^ s = 0) (hv : (v - (d.v : R)) ^ p ^ s = 0) :
    u ^ p ^ s * P N (y ^ p ^ s) = v ^ p ^ s * P M (x ^ p ^ s) := by
  rw [pow_eq_center hx, pow_eq_center hy, pow_eq_center hu, pow_eq_center hv]
  exact c.cross_mul d

end Frobenius

/-- Moving powers of the second product to the first clears the denominator. -/
theorem move_power {u v x y : R} (he : u * y = v * x) {b i l D : ℕ}
    (hb : l ≤ b) (hD : D ≤ i + l) :
    u^b * (x^i * y^l) = x^D * (u^(b-l) * v^l * x^(i+l-D)) := by
  calc
    _ = u^(b-l) * x^i * (u*y)^l := by
      rw [mul_pow, show u^b = u^(b-l)*u^l from by rw [← pow_add, Nat.sub_add_cancel hb]]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = u^(b-l) * v^l * x^(i+l) := by
      rw [he, mul_pow, pow_add]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by
      rw [show x^(i+l) = x^D*x^(i+l-D) from by rw [← pow_add, Nat.add_sub_of_le hD]]
      simp only [mul_assoc, mul_left_comm, mul_comm]

end Singmaster.Products
