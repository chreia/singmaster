module

public import Wide.Polarization.Witt.Statement

/-!
# Grading the Witt coordinate substitutions
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι K R : Type} [CommRing K] [CommRing R]

/-- Closure laws for ordinary or iterated homogeneous polynomials. -/
structure Grade (R : Type) [CommRing R] where
  atDeg : ℕ → R → Prop
  zero (n : ℕ) : atDeg n 0
  one : atDeg 0 1
  neg {n : ℕ} {a : R} : atDeg n a → atDeg n (-a)
  add {n : ℕ} {a b : R} : atDeg n a → atDeg n b → atDeg n (a + b)
  mul {m n : ℕ} {a b : R} : atDeg m a → atDeg n b → atDeg (m + n) (a * b)

def plain (K : Type) [CommRing K] (w : ι → ℕ) : Grade (MvPolynomial ι K) where
  atDeg n F := F.IsWeightedHomogeneous w n
  zero := isWeightedHomogeneous_zero _ _
  one := isWeightedHomogeneous_one _ _
  neg h := h.neg
  add h h' := h.add h'
  mul h h' := h.mul h'

namespace Grade

variable (g : Grade R)

theorem nat (a : ℕ) : g.atDeg 0 (a : R) := by
  induction a with
  | zero => rw [Nat.cast_zero]; exact g.zero _
  | succ a ha => rw [Nat.cast_succ]; exact g.add ha g.one

theorem pow {n : ℕ} {a : R} (ha : g.atDeg n a) (k : ℕ) :
    g.atDeg (k*n) (a^k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact g.one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact g.mul ih ha

theorem sum {n : ℕ} {α : Type} (s : Finset α) (f : α → R)
    (hf : ∀ i ∈ s, g.atDeg n (f i)) : g.atDeg n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact g.zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact g.add (hf _ (Finset.mem_insert_self _ _))
      (ih (fun _ hi => hf _ (Finset.mem_insert_of_mem hi)))

theorem subst {F : MvPolynomial ι K} {w : ι → ℕ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous w n) (f : MvPolynomial ι K →+* R)
    (hc : ∀ r : K, g.atDeg 0 (f (C r)))
    (hx : ∀ j : ι, g.atDeg (w j) (f (X j))) : g.atDeg n (f F) := by
  rw [F.as_sum, map_sum]
  refine g.sum _ _ (fun e he => ?_)
  have hm := hF (mem_support_iff.mp he)
  generalize F.coeff e = a
  rw [← hm]
  clear hm he
  induction e using Finsupp.induction₂ with
  | zero => rw [_root_.map_zero]; exact hc a
  | add_single i b e _ _ ih =>
    rw [map_add, Finsupp.weight_single, smul_eq_mul, monomial_add_single, map_mul, map_pow]
    exact g.mul ih (g.pow (hx _) _)

variable {p n : ℕ}

def vec (n : ℕ) (a : W p R) : Prop :=
  g.atDeg n a.lo ∧ g.atDeg (p*n) a.hi

theorem carry {a b : R} (ha : g.atDeg n a) (hb : g.atDeg n b) :
    g.atDeg (p*n) (Contact.carry p a b) := by
  apply g.neg
  refine g.sum _ _ ?_
  intro i hi
  have hip : i < p := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
  have h := g.mul (g.mul (g.pow ha i) (g.pow hb (p-i))) (g.nat (p.choose i / p))
  rw [add_zero, ← add_mul, Nat.add_sub_of_le hip.le] at h
  exact h

theorem vec_add {a b : W p R} (ha : g.vec n a) (hb : g.vec n b) :
    g.vec n (a+b) :=
  ⟨g.add ha.1 hb.1, g.add (g.add ha.2 hb.2) (g.carry ha.1 hb.1)⟩

theorem vec_mul {a b : W p R} (ha : g.vec 0 a) (hb : g.vec n b) :
    g.vec n (a*b) := by
  have h := g.mul ha.1 hb.1
  have h₁ := g.mul (g.pow ha.1 p) hb.2
  have h₂ := g.mul (g.pow hb.1 p) ha.2
  rw [zero_add] at h
  rw [mul_zero, zero_add] at h₁
  rw [mul_zero, add_zero] at h₂
  exact ⟨h, g.add h₁ h₂⟩

theorem vec_sum [Fact p.Prime] [CharP R p] (s : Finset ι) (f : ι → W p R)
    (hf : ∀ i, g.vec n (f i)) : g.vec n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨g.zero _, g.zero _⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact g.vec_add (hf _) ih

end Grade

end Singmaster.Polarization.Witt

