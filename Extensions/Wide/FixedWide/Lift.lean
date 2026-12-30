module

public import Wide.FixedWide.Digits

/-!
# Numeral lifting at a simulation modulus

After reducing all inputs modulo q, the units digit absorbs the discrepancy
between the reconstructed value and the chosen integer lift of the short row.
-/

@[expose] public section

namespace Singmaster.FixedWide

theorem sum_modEq {I : Type*} {q : ℤ} {x y : I → ℤ} (s : Finset I)
    (h : ∀ i, x i ≡ y i [ZMOD q]) :
    ∑ i ∈ s, x i ≡ ∑ i ∈ s, y i [ZMOD q] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

namespace Numeral

variable {a q y M e : ℕ}

def reduce (z : Numeral a) (q : ℕ) : Numeral a :=
  ⟨z.radix % q, fun i => z.digit i % (q : ℤ)⟩

def correct (z : Numeral a) (y : ℕ) : Numeral a :=
  ⟨z.radix, fun i => z.digit i + if i = 0 then (y : ℤ) - z.value else 0⟩

def lift (z : Numeral a) (q y : ℕ) : Numeral a :=
  (z.reduce q).correct y

theorem lift_radix (z : Numeral a) (q y : ℕ) : (z.lift q y).radix = z.radix % q := rfl

theorem correct_value (z : Numeral a) (y : ℕ) : (z.correct y).value = y := by
  unfold value correct
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ 0]
  simp [value]

theorem lift_value (z : Numeral a) (q y : ℕ) : (z.lift q y).value = y :=
  correct_value _ _

theorem reduce_digit (z : Numeral a) (q : ℕ) (i : Fin (a+1)) :
    (z.reduce q).digit i ≡ z.digit i [ZMOD (q : ℤ)] := by
  exact Int.emod_emod _ _

theorem reduce_value (z : Numeral a) (q : ℕ) :
    (z.reduce q).value ≡ z.value [ZMOD (q : ℤ)] := by
  refine sum_modEq _ fun i => (reduce_digit z q i).mul ?_
  exact (Int.natCast_modEq_iff.mpr (Nat.mod_modEq z.radix q)).pow i.val

theorem lift_digit (z : Numeral a) (hy : (y : ℤ) ≡ z.value [ZMOD (q : ℤ)])
    (i : Fin (a+1)) : (z.lift q y).digit i ≡ z.digit i [ZMOD (q : ℤ)] := by
  have hz : (y:ℤ) - (z.reduce q).value ≡ 0 [ZMOD (q:ℤ)] := by
    simpa using hy.sub (z.reduce_value q)
  simp only [lift, correct]
  split
  · simpa using (z.reduce_digit q i).add hz
  · simpa using z.reduce_digit q i

theorem reduce_digit_le (z : Numeral a) (hq : 0 < q) (i : Fin (a+1)) :
    ((z.reduce q).digit i).natAbs ≤ q := by
  have hq' : 0 < (q : ℤ) := by omega
  have hi := Int.emod_nonneg (z.digit i) hq'.ne'
  have hi' := Int.emod_lt_of_pos (z.digit i) hq'
  simp only [reduce]
  omega

theorem reduce_value_le (z : Numeral a) (hq : 0 < q) :
    ((z.reduce q).value).natAbs ≤ (a+1)*q^(a+1) := by
  apply (Int.natAbs_sum_le _ _).trans
  have he (i : Fin (a+1)) : ((z.reduce q).digit i *
      ((z.reduce q).radix:ℤ)^i.val).natAbs ≤ q^(a+1) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, pow_succ']
    exact Nat.mul_le_mul (z.reduce_digit_le hq i)
      ((Nat.pow_le_pow_left (Nat.mod_lt z.radix hq).le _).trans
        (Nat.pow_le_pow_right hq (by omega)))
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i)

theorem lift_digit_le (z : Numeral a) (hq : 0 < q) (y : ℕ) (i : Fin (a+1)) :
    ((z.lift q y).digit i).natAbs ≤ q+y+(a+1)*q^(a+1) := by
  have hd := z.reduce_digit_le hq i
  have hv := z.reduce_value_le hq
  unfold lift correct
  apply (Int.natAbs_add_le _ _).trans
  split
  · have hy := Int.natAbs_sub_le (y:ℤ) (z.reduce q).value
    rw [Int.natAbs_natCast] at hy
    omega
  · simp only [Int.natAbs_zero]
    omega

end Numeral
end Singmaster.FixedWide
