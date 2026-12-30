module

public import Pascal.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Shifted factorial products

A window of length M containing the m original factors has a quotient
by the common binomial coefficient. Only the M - m extra factors and
the denominator m! contribute to its size.
-/

@[expose] public section

namespace Singmaster.Products

variable {n m M a t x g : ℕ}

/-- The product as a polynomial function, including at integer centers. -/
def P {R : Type*} [CommRing R] (M : ℕ) (x : R) : R :=
  ∏ j ∈ Finset.range M, (x - (j : R))

theorem P_natCast {R : Type*} [CommRing R] (M x : ℕ) :
    P M (x : R) = (x.descFactorial M : R) := by
  induction M with
  | zero => simp [P]
  | succ k ih =>
    rw [P, Finset.prod_range_succ, ← P, ih, Nat.descFactorial_succ, Nat.cast_mul,
      mul_comm]
    by_cases h : k ≤ x
    · rw [Nat.cast_sub h]
    · rw [Nat.descFactorial_of_lt (by omega : x < k), Nat.cast_zero, mul_zero, mul_zero]

/-- Quotient at the upper endpoint x of an enlarged window. -/
def V (t M x : ℕ) : ℕ := x.descFactorial M / t

/-- Splitting off the factors on either side of the original window. -/
theorem shifted_factorization (ht : n.choose m = t) (hm : m ≤ M) (ha : a ≤ M - m) :
    (n + a).descFactorial M =
      t * (((n - m).descFactorial (M - m - a) * (n + a).descFactorial a) *
        m.factorial) := by
  rw [← Nat.descFactorial_mul_descFactorial (n := n + a) (k := a) (m := M)
    (by omega), Nat.add_sub_cancel]
  rw [← Nat.descFactorial_mul_descFactorial (n := n) (k := m) (m := M - a)
    (by omega), Nat.descFactorial_eq_factorial_mul_choose n m, ht,
    show M - a - m = M - m - a by omega]
  ac_rfl

theorem dvd_shifted (ht : n.choose m = t) (hm : m ≤ M) (ha : a ≤ M - m) :
    t ∣ (n + a).descFactorial M :=
  ⟨_, shifted_factorization ht hm ha⟩

theorem V_graph (hd : t ∣ x.descFactorial M) :
    x.descFactorial M = t * V t M x :=
  (Nat.mul_div_cancel' hd).symm

theorem V_pos (hx : M ≤ x) (hd : t ∣ x.descFactorial M) :
    0 < V t M x := by
  have hp := Nat.descFactorial_pos.mpr hx
  rw [V_graph hd] at hp
  exact Nat.pos_of_mul_pos_left hp

theorem V_le (ht : n.choose m = t) (hm : m ≤ M) (ha : a ≤ M - m) :
    V t M (n + a) ≤ (n + M) ^ (M - m) * m.factorial := by
  unfold V
  rw [shifted_factorization ht hm ha]
  by_cases hp : t = 0
  · simp [hp]
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
  refine Nat.mul_le_mul_right _ ?_
  have h₁ : (n - m).descFactorial (M - m - a) ≤ (n + M) ^ (M - m - a) :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : (n + a).descFactorial a ≤ (n + M) ^ a :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by rw [← Nat.pow_add, Nat.sub_add_cancel ha])

theorem V_le_add (ht : n.choose m = t) {b : ℕ} (ha : a ≤ b) :
    V t (m + b) (n + a) ≤ (n + (m + b)) ^ b * m.factorial := by
  simpa using V_le (M := m + b) (a := a) ht (by omega) (by omega)

/-- A row of the graph with positive quotient and common multiplier g. -/
structure Center (g M : ℕ) where
  x : ℕ
  v : ℕ
  le_x : M ≤ x
  pos : 0 < v
  graph : x.descFactorial M = g * v

namespace Center

/-- A target row at shift a. -/
def target (ht : n.choose m = t) (hm : m ≤ M) (ha : a ≤ M - m)
    (hx : M ≤ n + a) : Center t M where
  x := n + a
  v := V t M (n + a)
  le_x := hx
  pos := V_pos hx (dvd_shifted ht hm ha)
  graph := V_graph (dvd_shifted ht hm ha)

theorem P_eq {R : Type*} [CommRing R] (c : Center g M) :
    P M (c.x : R) = (g : R) * c.v := by
  rw [P_natCast, c.graph, Nat.cast_mul]

/-- Any two rows with the same multiplier satisfy the four-coordinate equation. -/
theorem cross_mul {R : Type*} [CommRing R] {N : ℕ} (c : Center g M) (d : Center g N) :
    (c.v : R) * P N (d.x : R) = (d.v : R) * P M (c.x : R) := by
  rw [d.P_eq, c.P_eq]
  ac_rfl

end Center

end Singmaster.Products
