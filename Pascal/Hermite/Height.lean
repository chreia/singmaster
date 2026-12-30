module

public import Pascal.Hermite.Growth
public import Pascal.Hermite.Sampling

/-!
# Common height bounds for Hermite layers

All bounds use natural numbers and absolute row sums of the cleared
matrices. In particular no factor depending on the number of blocks
is charged for a family of simultaneous translations.
-/

@[expose] public section

namespace Singmaster.Hermite

open Singmaster.Products Finset Polynomial

variable {m ν j h H B : ℕ} {t : ℤ}

theorem mass_C (a : ℤ) : mass (C a) = a.natAbs := by
  rw [← monomial_zero_left, mass_monomial]

theorem mass_comp (f g : ℤ[X]) (hH : 1 ≤ H) (hg : mass g ≤ H) :
    mass (f.comp g) ≤ mass f * H^f.natDegree := by
  conv_rhs => rw [mass, Finset.sum_mul]
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine (mass_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  refine (mass_mul_le _ _).trans ?_
  rw [mass_C]
  exact Nat.mul_le_mul_left _ ((mass_pow_le _ _).trans
    ((Nat.pow_le_pow_left hg i).trans (Nat.pow_le_pow_right hH (le_natDegree_of_mem_supp i hi))))

private theorem mass_product {ι : Type*} {s : Finset ι} {f : ι → ℤ[X]}
    (h : ∀ i ∈ s, mass (f i) ≤ H) : mass (∏ i ∈ s, f i) ≤ H^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact (mass_mul_le _ _).trans (Nat.mul_le_mul (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

private theorem factorial_bound (hH : m+2 ≤ H) : m.factorial ≤ H^m :=
  (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)

private theorem mass_nodal (j : ℕ) (hH : m+2 ≤ H) :
    mass (nodal m j) ≤ H^(m+m) := by
  rw [nodal, pow_add]
  refine (mass_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
  · rw [mass_C]
    exact (normalize_le m j).trans (factorial_bound hH)
  · have hc : ((range m).erase j).card ≤ m :=
      (Finset.card_le_card (Finset.erase_subset j _)).trans_eq (card_range m)
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < H) hc)
    apply mass_product
    intro i hi
    have := mem_range.mp (mem_erase.mp hi).2
    refine (mass_sub_le _ _).trans ?_
    rw [mass_X, mass_natCast]
    omega

private theorem count_pow (k : ℕ) (hH : 2 ≤ H) : k ≤ H^k :=
  (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hH _)

private theorem mass_lower (j ν h : ℕ) (hH : m+2 ≤ H) :
    mass (lower m ν (localData m j ν h)) ≤ H^(ν+(m*ν+ν)+m*ν) := by
  have h₂ : 2 ≤ H := by omega
  let K := 2^(m*ν+ν) * m.factorial^ν
  calc
    _ ≤ ∑ _k ∈ range ν, K := by
      refine (mass_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro k hk
      rw [C_mul_X_pow_eq_monomial, mass_monomial]
      exact Growth.lower_bound (Growth.localData_bound _ _ _ _) (mem_range.mp hk)
    _ = ν * K := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ H^ν * (H^(m*ν+ν) * (H^m)^ν) :=
      Nat.mul_le_mul (count_pow _ h₂) (Nat.mul_le_mul
        (Nat.pow_le_pow_left h₂ _) (Nat.pow_le_pow_left (factorial_bound hH) _))
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega

theorem mass_cardinal (hj : j < m) (ν h : ℕ) (hH : m+2 ≤ H) :
    mass (cardinal m ν j h) ≤ H^(7*m*ν) := by
  have h₁ : 1 ≤ H := by omega
  have hh : mass (X-C (j : ℤ)) ≤ H := by
    refine (mass_sub_le _ _).trans ?_
    rw [mass_X, mass_C, Int.natAbs_natCast]
    omega
  have hc := mass_comp (lower m ν (localData m j ν h)) _ h₁ hh
  have hd := (degree_lower m ν (localData m j ν h)).trans (Nat.sub_le _ _)
  have hw := hc.trans (Nat.mul_le_mul (mass_lower j ν h hH) (Nat.pow_le_pow_right h₁ hd))
  have hb := (mass_pow_le (nodal m j) ν).trans (Nat.pow_le_pow_left (mass_nodal j hH) _)
  refine (mass_mul_le _ _).trans ((Nat.mul_le_mul hb hw).trans ?_)
  rw [← pow_mul, ← pow_add, ← pow_add, add_mul, mul_assoc 7]
  exact Nat.pow_le_pow_right h₁ (by have := Nat.le_mul_of_pos_left ν (Nat.zero_lt_of_lt hj); omega)

theorem entry_le (ht : t.natAbs ≤ B) (j i : Index m ν) :
    (num m ν t j i).natAbs ≤ (2+m+B)^(8*m*ν) := by
  have h₁ : 1 ≤ 2+m+B := by omega
  have hs : mass (X+C ((j.1.val : ℤ)+t)) ≤ 2+m+B := by
    refine (mass_add_le _ _).trans ?_
    rw [mass_X, mass_C]
    have hj := j.1.isLt
    have h := Int.natAbs_add_le (j.1.val : ℤ) t
    rw [Int.natAbs_natCast] at h
    omega
  have hd := degree_cardinal i.1.isLt (Nat.zero_lt_of_lt i.2.isLt) i.2.val
  have hm := mass_cardinal i.1.isLt ν i.2.val (by omega : m+2 ≤ 2+m+B)
  rw [num, Matrix.of_apply, sample, translate_apply]
  refine (coeff_le_mass _ _).trans ((mass_comp _ _ h₁ hs).trans ?_)
  exact (Nat.mul_le_mul hm (Nat.pow_le_pow_right h₁ hd.le)).trans_eq
    (by rw [← pow_add]; congr 1; ring)

theorem row_le_sharp (ht : t.natAbs ≤ B) (j : Index m ν) :
    ∑ i, (num m ν t j i).natAbs ≤ (2+m+B)^(9*m*ν) := by
  calc
    _ ≤ ∑ _i : Index m ν, (2+m+B)^(8*m*ν) := Finset.sum_le_sum fun i _ => entry_le ht j i
    _ = m*ν * (2+m+B)^(8*m*ν) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Index, Fintype.card_prod,
        Fintype.card_fin]
    _ ≤ _ := (Nat.mul_le_mul_right _ (count_pow (m*ν) (by omega : 2 ≤ 2+m+B))).trans_eq
      (by rw [← pow_add]; congr 1; ring)

theorem row_le (ht : t.natAbs ≤ B) (j : Index m ν) :
    ∑ i, (num m ν t j i).natAbs ≤ (2+m+B)^(12*m*ν) :=
  (row_le_sharp ht j).trans (Nat.pow_le_pow_right (by omega) (by gcongr; decide))

theorem den_le (m ν B : ℕ) : den m ν ≤ (2+m+B)^(12*m*ν) := by
  refine (Nat.pow_le_pow_left (factorial_bound (by omega : m+2 ≤ 2+m+B)) (2*ν)).trans ?_
  rw [← pow_mul, ← mul_assoc, mul_comm m]
  exact Nat.pow_le_pow_right (by omega) (by gcongr; decide)

end Singmaster.Hermite
