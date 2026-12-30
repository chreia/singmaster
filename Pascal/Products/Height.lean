module

public import Pascal.Products.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Coefficient bounds for the ordinary factorial block

The sum of the absolute coefficients of P M X is exactly M factorial.
The same estimate after taking powers follows by submultiplicativity.
All inequalities are over natural numbers.
-/

@[expose] public section

namespace Singmaster.Products

open Polynomial Finset

/-- Sum of absolute coefficients over the finite support. -/
noncomputable def mass (f : ℤ[X]) : ℕ :=
  ∑ i ∈ f.support, (f.coeff i).natAbs

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

@[simp] theorem mass_monomial (i : ℕ) (c : ℤ) :
    mass (monomial i c) = c.natAbs := by
  by_cases hc : c = 0
  · simp [hc]
  rw [mass, support_monomial i hc, Finset.sum_singleton, coeff_monomial_same]

@[simp] theorem mass_one : mass 1 = 1 := by
  rw [← monomial_zero_one, mass_monomial]
  rfl

@[simp] theorem mass_X : mass X = 1 := by
  rw [← monomial_one_one_eq_X, mass_monomial]
  rfl

@[simp] theorem mass_natCast (n : ℕ) : mass (n : ℤ[X]) = n := by
  rw [← C_eq_natCast, ← monomial_zero_left, mass_monomial, Int.natAbs_natCast]

@[simp] theorem mass_neg (f : ℤ[X]) : mass (-f) = mass f := by
  simp only [mass, Polynomial.support_neg, coeff_neg, Int.natAbs_neg]

theorem mass_eq_sum_of_subset {f : ℤ[X]} {s : Finset ℕ} (hs : f.support ⊆ s) :
    mass f = ∑ i ∈ s, (f.coeff i).natAbs := by
  apply Finset.sum_subset hs
  intro i _ hi
  rw [Polynomial.notMem_support_iff.mp hi, Int.natAbs_zero]

theorem coeff_le_mass (f : ℤ[X]) (i : ℕ) : (f.coeff i).natAbs ≤ mass f := by
  by_cases h : i ∈ f.support
  · exact Finset.single_le_sum (fun j _ => Nat.zero_le (f.coeff j).natAbs) h
  · rw [Polynomial.notMem_support_iff.mp h, Int.natAbs_zero]
    exact Nat.zero_le _

theorem mass_add_le (f g : ℤ[X]) : mass (f+g) ≤ mass f + mass g := by
  let s := f.support ∪ g.support
  have hf : f.support ⊆ s := Finset.subset_union_left
  have hg : g.support ⊆ s := Finset.subset_union_right
  rw [mass_eq_sum_of_subset (Polynomial.support_add (p := f) (q := g)),
    mass_eq_sum_of_subset hf, mass_eq_sum_of_subset hg, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add]
  exact Int.natAbs_add_le _ _

theorem mass_sub_le (f g : ℤ[X]) : mass (f-g) ≤ mass f + mass g := by
  rw [sub_eq_add_neg]
  exact (mass_add_le f (-g)).trans_eq (by rw [mass_neg])

theorem mass_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mass_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem mass_mul_le (f g : ℤ[X]) : mass (f*g) ≤ mass f * mass g := by
  have ex (u : ℤ[X]) : u = ∑ i ∈ u.support, monomial i (u.coeff i) := by
    simpa only [Polynomial.sum_def] using (Polynomial.sum_monomial_eq u).symm
  conv_lhs => rw [ex f, ex g, Finset.sum_mul]
  conv_rhs => unfold mass; rw [Finset.sum_mul]
  refine (mass_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (mass_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [monomial_mul_monomial, mass_monomial, Int.natAbs_mul]

theorem mass_pow_le (f : ℤ[X]) (a : ℕ) : mass (f^a) ≤ mass f ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_succ]
    exact (mass_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem mass_P_le (M : ℕ) : mass (P M (X : ℤ[X])) ≤ M.factorial := by
  induction M with
  | zero => simp [P]
  | succ m ih =>
    rw [P, Finset.prod_range_succ_comm, ← P, Nat.factorial_succ]
    refine (mass_mul_le _ _).trans (Nat.mul_le_mul ?_ ih)
    exact (mass_sub_le _ _).trans_eq (by rw [mass_X, mass_natCast, Nat.add_comm])

theorem eval_natAbs_le {B : ℕ} {x : ℤ} (hB : 1 ≤ B) (hx : x.natAbs ≤ B)
    (f : ℤ[X]) : (f.eval x).natAbs ≤ mass f * B^f.natDegree := by
  rw [eval_eq_sum, Polynomial.sum_def, mass, Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hx i).trans
    (Nat.pow_le_pow_right hB (Polynomial.le_natDegree_of_mem_supp i hi)))

theorem P_neg_one_natAbs (M : ℕ) : (P M (-1 : ℤ)).natAbs = M.factorial := by
  induction M with
  | zero => simp [P]
  | succ m ih =>
    rw [P, Finset.prod_range_succ_comm, ← P, Int.natAbs_mul, ih, Nat.factorial_succ]
    rw [show (-1 : ℤ) - m = -((m+1 : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]

theorem mass_P (M : ℕ) : mass (P M (X : ℤ[X])) = M.factorial := by
  apply Nat.le_antisymm (mass_P_le M)
  have he : (P M (X : ℤ[X])).eval (-1) = P M (-1 : ℤ) := by
    simpa using map_P (evalRingHom (-1 : ℤ)) M X
  have h := eval_natAbs_le (B := 1) (x := -1) le_rfl (by decide) (P M (X : ℤ[X]))
  rwa [he, P_neg_one_natAbs, one_pow, Nat.mul_one] at h

theorem mass_P_pow_le (M a : ℕ) : mass (P M (X : ℤ[X]) ^ a) ≤ M.factorial ^ a :=
  (mass_pow_le _ _).trans_eq (by rw [mass_P])

theorem mass_P_pow_mul_le (M a : ℕ) (f : ℤ[X]) :
    mass (P M (X : ℤ[X]) ^ a * f) ≤ M.factorial ^ a * mass f :=
  (mass_mul_le _ _).trans (Nat.mul_le_mul_right _ (mass_P_pow_le _ _))

end Singmaster.Products
