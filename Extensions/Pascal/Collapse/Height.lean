module

public import Pascal.Collapse.API

/-!
# Costs of the eight graph coordinates

A unit of row degree costs one, a quotient degree costs the row length
and a positive coordinate costs the length times the characteristic.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Slot MvPolynomial

variable {p M a b d : ℕ} {K : Type*} [CommRing K]

def price (p M : ℕ) : Increment → ℕ :=
  Sum.elim (point 1 1 (p*M) (p*M)) (point M M (p*M) (p*M))

theorem price_width (p M : ℕ) (i : Increment) :
    width p M M i * price p M i = p*M := by
  rcases i with i|i <;> cases i <;>
    simp [width, size, dx, dy, dv, pos, price, point]

def Height (p M k : ℕ) (f : Jet K) : Prop :=
  ∀ i, degreeOf i f * price p M i ≤ k

namespace Height

variable {f g : Jet K}

theorem mono (hf : Height p M a f) (h : a ≤ b) : Height p M b f :=
  fun i => (hf i).trans h

theorem const (p M : ℕ) (x : K) : Height p M 0 (C x) := by
  intro i; simp

theorem var [Nontrivial K] (p M : ℕ) (i : Increment) :
    Height p M (price p M i) (X i : Jet K) := by
  intro j
  rw [degreeOf_X]
  split
  · next h => simp [h]
  · simp

theorem add (hf : Height p M a f) (hg : Height p M a g) : Height p M a (f+g) := by
  intro i
  refine (Nat.mul_le_mul_right _ (degreeOf_add_le i f g)).trans ?_
  rcases le_total (degreeOf i f) (degreeOf i g) with h|h
  · rw [max_eq_right h]; exact hg i
  · rw [max_eq_left h]; exact hf i

theorem neg (hf : Height p M a f) : Height p M a (-f) := by
  intro i
  rw [degreeOf_neg]
  exact hf i

theorem sub (hf : Height p M a f) (hg : Height p M a g) : Height p M a (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Height p M a f) (hg : Height p M b g) : Height p M (a+b) (f*g) := by
  intro i
  refine (Nat.mul_le_mul_right _ (degreeOf_mul_le i f g)).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add (hf i) (hg i)

theorem pow (hf : Height p M a f) (d : ℕ) : Height p M (d*a) (f^d) := by
  intro i
  refine (Nat.mul_le_mul_right _ (degreeOf_pow_le i f d)).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left d (hf i)

theorem unscale (hf : Height p M a f) (hp : 0 < p) (hm : 0 < M)
    (h : a ≤ d*(p*M)) (i : Increment) : degreeOf i f ≤ d * width p M M i := by
  have hw := price_width p M i
  have hc : 0 < price p M i := Nat.pos_of_mul_pos_left
    (show 0 < width p M M i * price p M i by rw [hw]; exact Nat.mul_pos hp hm)
  apply Nat.le_of_mul_le_mul_right _ hc
  rw [Nat.mul_assoc, hw]
  exact (hf i).trans h

end Height

end Singmaster.Collapse

