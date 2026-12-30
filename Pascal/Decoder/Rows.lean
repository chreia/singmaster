module

public import Pascal.Decoder.Repeat

/-!
# The scalar polynomial pair as a row of the two probes

Collect equal ordinary monomials. Each resulting entry is a polynomial
in the repeated Witt blocks. Pairing it with an ordinary column recovers
the corresponding Taylor coefficient exactly.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Majority Graph MvPolynomial
open Products (Exp4 Grid shift P)

variable {K ι A B : Type} [Field K]
variable {m k t J c d p : ℕ} {r₁ r₂ : Exp4 → Prop}

/-- An ordinary row index in either block. -/
abbrev RowIndex (r₁ r₂ : Exp4 → Prop) := Subtype r₁ ⊕ Subtype r₂

/-- The two sets of coefficient polynomials, on disjoint indices. -/
noncomputable def pack (r₁ r₂ : Exp4 → Prop) (F G : Mix ι K) :
    RowIndex r₁ r₂ → Pool ι K :=
  Sum.elim (fun s => F.coeff s.1) (fun s => G.coeff s.1)

noncomputable def contract {E : Type} [Fintype E] (v : E → Pool ι K) (w : E → K) :
    Pool ι K := ∑ i, v i * C (w i)

theorem pack_weighted [DecidableEq ι] {F G : Mix ι K}
    (h : ∀ j, (columnDegree K p j).bound d F ∧ (columnDegree K p j).bound d G)
    (i : RowIndex r₁ r₂) (j : ι) : Weighted (localWeight p j) d (pack r₁ r₂ F G i) := by
  cases i with
  | inl i => exact (h j).1 i.1
  | inr i => exact (h j).2 i.1

variable {rows : Exp4 → Prop} [Fintype (Subtype rows)]

theorem sum_rows {F : Mix ι K} (hs : ∀ i ∈ F.support, rows i) :
    F = ∑ s : Subtype rows, C (F.coeff s.1) * monomial s.1 1 := by
  classical
  apply MvPolynomial.ext
  intro i
  rw [coeff_sum]
  by_cases hi : rows i
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Subtype rows)]
    · simp [C_mul_monomial]
    · intro j _ hj
      have hne : j.1 ≠ i := fun e => hj (Subtype.ext e)
      simp [C_mul_monomial, coeff_monomial, hne]
    · simp
  · rw [Finset.sum_eq_zero]
    · exact not_ne_iff.mp fun hne => hi (hs i (mem_support_iff.mpr hne))
    · intro j _
      have hne : j.1 ≠ i := fun e => hi (e ▸ j.2)
      simp [C_mul_monomial, coeff_monomial, hne]

theorem read_column {F : Mix ι K} (hs : ∀ i ∈ F.support, rows i)
    (g : Grid A B K) (H : MvPolynomial (Fin 4) K) (i : (A × B) × Products.Jet J) :
    contract (fun s : Subtype rows => F.coeff s.1) (g.columns J H rows i) =
      (shift (C ∘ g.point i.1) (oIn ι H * F)).coeff i.2.1 := by
  conv_rhs => rw [sum_rows hs]
  rw [Finset.mul_sum, map_sum, coeff_sum, contract]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_left_comm (oIn ι H), map_mul, Products.shift_C, coeff_C_mul, Grid.columns]
  rw [Products.map_coeff_shift (C : K →+* Pool ι K) (w := C ∘ g.point i.1) (fun _ => rfl),
    map_mul, map_monomial, map_one]
  rfl

variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]

theorem read_S₁ {F G : Mix ι K} (hs : ∀ i ∈ F.support, r₁ i)
    (g : Grid A B K) (i : (A × B) × Products.Jet J) :
    contract (pack r₁ r₂ F G) (g.S₁ J r₁ r₂ i) =
      (shift (C ∘ g.point i.1) F).coeff i.2.1 := by
  have he := read_column hs g 1 i
  rw [map_one, one_mul] at he
  rw [← he]
  simp only [contract, pack, Grid.S₁, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, add_zero]

theorem read_S₂ {F G : Mix ι K} (hs : ∀ i ∈ G.support, r₂ i)
    (g : Grid A B K) (i : (A × B) × Products.Jet J) (m d : ℕ) :
    contract (pack r₁ r₂ F G) (g.S₂ m d J r₁ r₂ i) =
      (shift (C ∘ g.point i.1) (divisor ι K m ^ d * G)).coeff i.2.1 := by
  have he := read_column hs g (P m (X 0) ^ d) i
  rw [map_pow, Products.map_P, oIn, map_X] at he
  rw [divisor, ← he]
  simp only [contract, pack, Grid.S₂, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero, zero_add]

end Singmaster.Decoder
