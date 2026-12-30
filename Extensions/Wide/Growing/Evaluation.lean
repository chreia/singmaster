module

public import Wide.FixedWide.Statement
public import Wide.Growing.Pack

/-!
# Reading a chosen ordinary coefficient in a joint Witt jet

Multiplication by a selector leaves the same agreement on every auxiliary
grid. On the target grid only the chosen label needs a unit identity.
-/

@[expose] public section
noncomputable section

namespace Singmaster.FixedWide
open Polarization.Witt MvPolynomial
open Products (Grid Agree Exp4)

variable {a p J j x t M k : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [CharP K p]
    {z : Inputs a → ℤ} {A B : Mixed a K}

theorem Agrees.mul_left (h : Agrees p J z A B) (F : Mixed a K) :
    Agrees p J z (F*A) (F*B) := by
  intro i
  rw [← mul_sub, testCoeff, map_mul, coeff_mul, map_sum]
  refine Ideal.sum_mem _ fun q hq => ?_
  have hi := i.prop
  rw [← Finset.mem_antidiagonal.mp hq, map_add] at hi
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (h ⟨q.2,by omega⟩)

theorem Agrees.at_coeff (h : Agrees p J z A B) (hj : j ≤ J) (i : Products.Jet j) :
    shift p (codeCenter p z) (testCoeff z A i.val - testCoeff z B i.val) ∈
      Decoder.orderIdeal K (weight p) (J*p+1) := by
  simpa only [testCoeff, map_sub, coeff_sub] using h ⟨i.val,i.prop.trans hj⟩

namespace Family

variable (G : Family x t M k a)

theorem ordinaryCenter_eq (K : Type) [CommRing K] (b : Fin x × Fin 1) :
    ordinaryCenter (K := K) (G.input b) = C ∘ (G.ordinary K).point b := by
  funext i
  simp only [Function.comp_apply, ordinaryCenter, input_ordinary,
    ← G.cast_ordinary K, map_intCast]

theorem test_map (P : MvPolynomial (Fin 4) K) (b : Fin x × Fin 1) (q : Exp4) :
    testCoeff (G.input b) (map C P) q =
      C ((Products.shift ((G.ordinary K).point b) P).coeff q) := by
  rw [testCoeff, G.ordinaryCenter_eq]
  exact (Products.map_coeff_shift _ (fun _ => rfl) P q).symm

abbrev Entry (x j : ℕ) := (Fin x × Fin 1) × Products.Jet j

def Selects (P : MvPolynomial (Fin 4) K) (i : Entry x j) : Prop :=
  ∀ b, Agree j (Products.shift ((G.ordinary K).point b) P)
    (if b = i.1 then monomial i.2.1 1 else 0)

variable {G} {P : MvPolynomial (Fin 4) K} {i : Entry x j}

theorem Selects.value (h : G.Selects P i) (u : Entry x j) :
    testCoeff (G.input u.1) (map C P) u.2.1 = if u = i then 1 else 0 := by
  rw [G.test_map, h u.1 _ u.2.2]
  by_cases hu : u = i
  · subst u
    simp
  rw [ite_eq_right hu]
  by_cases hi : u.1 = i.1
  · have he : i.2.1 ≠ u.2.1 := fun e => hu (Prod.ext hi (Subtype.ext e.symm))
    simp [hi, coeff_monomial, he]
  · simp [hi]

theorem Selects.other (h : G.Selects P i) (u : Entry x j) (hne : u.1 ≠ i.1) (F : Mixed a K) :
    testCoeff (G.input u.1) (map C P * F) u.2.1 = 0 := by
  rw [testCoeff, map_mul, coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have hu := u.2.2
  rw [← Finset.mem_antidiagonal.mp hq, map_add] at hu
  have hq' := G.test_map P u.1 q.1
  rw [h u.1 _ (by omega), ite_eq_right hne] at hq'
  simp at hq'
  exact mul_eq_zero_of_left hq' _

theorem Selects.target (h : G.Selects P i) (hj : j ≤ J)
    (ha : Agrees p J (G.input i.1) A 1) (u : Entry x j) :
    shift p (codeCenter p (G.input u.1))
      (testCoeff (G.input u.1) (map C P * A) u.2.1 - if u = i then 1 else 0) ∈
      Decoder.orderIdeal K (weight p) (J*p+1) := by
  rw [← h.value u]
  by_cases he : u.1 = i.1
  · have hw := (ha.mul_left (map C P)).at_coeff hj u.2
    rw [mul_one] at hw
    rw [he]
    exact hw
  · have hz := h.other u he 1
    rw [mul_one] at hz
    rw [h.other u he, hz, sub_self, map_zero]
    exact Ideal.zero_mem _

end Family
end Singmaster.FixedWide
