module

public import Pascal.Products.Roots
public import Mathlib.Tactic.Ring

/-!
# Expanding a monomial in consecutive products

The prefix of length j is extended by one factor at a time. Upon reaching
the full length, reset the prefix and increment the exponent of the complete
product. This gives simultaneous expansion by the products in both variables
without division and without extending the coefficient ring.
-/

@[expose] public section

namespace Singmaster.Pair

open Singmaster.Products

variable {R : Type*} [CommRing R] {p m n a b : ℕ}

def piece (p m i j r : ℕ) (x : R) := x^r * P j (x^p) * P m (x^p)^i

/-- The total degree before and after a prefix extension is the same. -/
def length (p m i j r : ℕ) := r + (i*m+j)*p

theorem piece_succ (p m i j r : ℕ) (x : R) :
    piece p m i j (r+p) x =
      piece p m i (j+1) r x + (j : R) * piece p m i j r x := by
  unfold piece
  rw [show P (j+1) (x^p) = P j (x^p) * (x^p - (j : R)) by
        rw [P,P,Finset.prod_range_succ], pow_add]
  ring

theorem piece_full (p m i r : ℕ) (x : R) :
    piece p m i m r x = piece p m (i+1) 0 r x := by
  unfold piece
  rw [show P 0 (x^p) = 1 by simp [P], pow_succ]
  ring

theorem expand_prefix (hp : 0 < p) (hm : 0 < m) (x : R) (Good : R → Prop)
    (add : ∀ u v, Good u → Good v → Good (u+v))
    (scalar : ∀ (j : ℕ) u, Good u → Good ((j : R) * u))
    (h : ∀ i j r : ℕ, j < m → r < p → length p m i j r ≤ a →
      Good (piece p m i j r x)) : Good (x^a) := by
  suffices all : ∀ r i j : ℕ, j < m → length p m i j r ≤ a →
      Good (piece p m i j r x) by
    simpa [piece, P] using all a 0 0 hm (by simp [length])
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro i j hj hr
    by_cases hsmall : r < p
    · exact h i j r hj hsmall hr
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hsmall)
    rw [Nat.add_comm p, piece_succ]
    have hlt : t < p+t := by omega
    have h₁ : length p m i (j+1) t = length p m i j (p+t) := by
      unfold length
      ring
    refine add _ _ ?_ (scalar _ _ (ih t hlt i j hj (by unfold length at *; omega)))
    by_cases hnext : j+1 < m
    · exact ih t hlt i (j+1) hnext (h₁.trans_le hr)
    obtain rfl : m = j+1 := by omega
    rw [piece_full]
    refine ih t hlt (i+1) 0 hm (le_trans ?_ (h₁.trans_le hr))
    unfold length
    exact le_of_eq (by ring)

theorem length_bound {i j r : ℕ} (hj : j < m) (hr : r < p) :
    length p m i j r ≤ (i+1)*m*p := by
  have le := Nat.mul_le_mul_right p (show j+1 ≤ m from hj)
  rw [Nat.succ_mul] at le
  unfold length
  rw [Nat.succ_mul, add_mul, add_mul]
  omega

theorem index_bound {i j r B : ℕ} (hp : 0 < p) (hm : 0 < m)
    (h : length p m i j r ≤ B*m*p) : i ≤ B := by
  apply Nat.le_of_mul_le_mul_right _ hm
  apply Nat.le_of_mul_le_mul_right _ hp
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans h)

/-- Independent prefix expansions in the two row variables. -/
theorem expand_pair (hp : 0 < p) (hm : 0 < m) (hn : 0 < n)
    (x y c : R) (Good : R → Prop) (zero : Good 0)
    (add : ∀ u v, Good u → Good v → Good (u+v))
    (h : ∀ i j r l k s : ℕ, j < m → r < p → length p m i j r ≤ a →
      k < n → s < p → length p n l k s ≤ b →
      Good (c * (piece p m i j r x * piece p n l k s y))) :
    Good (c * (x^a * y^b)) := by
  have scalar (j : ℕ) (u : R) (hu : Good u) : Good ((j : R)*u) := by
    induction j with
    | zero => simpa using zero
    | succ j ih => rw [Nat.cast_succ, add_mul, one_mul]; exact add _ _ ih hu
  refine expand_prefix hp hm x (fun t => Good (c * (t * y^b))) ?_ ?_ ?_
  · intro u v hu hv
    simpa only [add_mul, mul_add] using add _ _ hu hv
  · intro j u hu
    convert scalar j _ hu using 1
    ring
  intro i j r hj hr ha
  refine expand_prefix hp hn y (fun t => Good (c * (piece p m i j r x * t))) ?_ ?_ ?_
  · intro u v hu hv
    simpa only [mul_add] using add _ _ hu hv
  · intro l u hu
    convert scalar l _ hu using 1
    ring
  exact fun l k s => h i j r l k s hj hr ha

end Singmaster.Pair
