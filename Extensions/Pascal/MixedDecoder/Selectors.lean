module

public import Pascal.MixedGeometry.Main
public import Pascal.MixedDecoder.Normalized
public import Wide.Growing.Evaluation

/-!
# Ordinary selectors on a square of displacement labels
-/

@[expose] public section
noncomputable section

namespace Singmaster.MixedDecoder
open Polarization.Witt MvPolynomial FixedWide
open Products (Agree Exp4)
open Displacement (Rows ordinary ordinary_cast)

variable {p J j e : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {A : Mixed 0 K}

def inputs (G : Rows e) (i : Fin (e+1) × Fin (e+1)) : Inputs 0 → ℤ :=
  input ((ordinary ℤ G).point i)

variable (G : Rows e)

theorem ordinaryCenter_eq (K : Type) [CommRing K] (b : Fin (e+1) × Fin (e+1)) :
    ordinaryCenter (K := K) (inputs G b) = C ∘ (ordinary K G).point b := by
  funext i
  simp only [Function.comp_apply, ordinaryCenter, inputs, input_apply,
    ← ordinary_cast K G, map_intCast]

theorem test_map (P : MvPolynomial (Fin 4) K) (b : Fin (e+1) × Fin (e+1)) (q : Exp4) :
    testCoeff (inputs G b) (map C P) q =
      C ((Products.shift ((ordinary K G).point b) P).coeff q) := by
  rw [testCoeff, ordinaryCenter_eq G]
  exact (Products.map_coeff_shift _ (fun _ => rfl) P q).symm

abbrev Entry (e j : ℕ) := (Fin (e+1) × Fin (e+1)) × Products.Jet j

def Selects (P : MvPolynomial (Fin 4) K) (i : Entry e j) : Prop :=
  ∀ b, Agree j (Products.shift ((ordinary K G).point b) P)
    (if b = i.1 then monomial i.2.1 1 else 0)

variable {G} {P : MvPolynomial (Fin 4) K} {i : Entry e j}

theorem Selects.value (h : Selects G P i) (u : Entry e j) :
    testCoeff (inputs G u.1) (map C P) u.2.1 = if u = i then 1 else 0 := by
  rw [test_map G, h u.1 _ u.2.2]
  by_cases hu : u = i
  · subst u
    simp
  rw [ite_eq_right hu]
  by_cases hi : u.1 = i.1
  · have he : i.2.1 ≠ u.2.1 := fun e => hu (Prod.ext hi (Subtype.ext e.symm))
    simp [hi, coeff_monomial, he]
  · simp [hi]

theorem Selects.other (h : Selects G P i) (u : Entry e j) (hne : u.1 ≠ i.1) (F : Mixed 0 K) :
    testCoeff (inputs G u.1) (map C P * F) u.2.1 = 0 := by
  rw [testCoeff, map_mul, coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have hu := u.2.2
  rw [← Finset.mem_antidiagonal.mp hq, map_add] at hu
  have hq' := test_map G P u.1 q.1
  rw [h u.1 _ (by omega), ite_eq_right hne] at hq'
  simp at hq'
  exact mul_eq_zero_of_left hq' _

theorem Selects.target (h : Selects G P i) (hj : j ≤ J)
    (ha : Agrees p J (inputs G i.1) A 1) (u : Entry e j) :
    shift p (codeCenter p (inputs G u.1))
      (testCoeff (inputs G u.1) (map C P * A) u.2.1 - if u = i then 1 else 0) ∈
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

end Singmaster.MixedDecoder
