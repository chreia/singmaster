module

public import Pascal.Decoder.Rows
public import Wide.Polarization.Witt.Statement

/-!
# Reading the ordinary polynomial pair over Witt channels

The two disjoint blocks of rows carry the ordinary coefficients of the
low polynomial and the high quotient. Reading the second block restores
its common divisor before taking the Taylor coefficient.
-/

@[expose] public section

namespace Singmaster.Growing

open MvPolynomial
open Products (Exp4 Grid shift P)
open Polarization.Witt (Scalar)
open Decoder (RowIndex)

variable {K ι A B : Type} [CommRing K] {J : ℕ} {r₁ r₂ : Exp4 → Prop}
    {F G : MvPolynomial (Fin 4) (Scalar ι K)}

noncomputable def pack (r₁ r₂ : Exp4 → Prop) (F G : MvPolynomial (Fin 4) (Scalar ι K)) :
    RowIndex r₁ r₂ → Scalar ι K :=
  Sum.elim (fun s => F.coeff s.1) (fun s => G.coeff s.1)

theorem pack_weighted {θ : ι × Bool → ℕ} {d : ℕ}
    (hf : ∀ i, Majority.Weighted θ d (F.coeff i))
    (hg : ∀ i, Majority.Weighted θ d (G.coeff i)) (s : RowIndex r₁ r₂) :
    Majority.Weighted θ d (pack r₁ r₂ F G s) := by
  cases s with
  | inl i => exact hf i.1
  | inr i => exact hg i.1

variable {rows : Exp4 → Prop} [Fintype (Subtype rows)]

private theorem sum_rows (hs : ∀ i ∈ F.support, rows i) :
    F = ∑ s : Subtype rows, C (F.coeff s.1) * monomial s.1 1 := by
  classical
  apply MvPolynomial.ext
  intro i
  rw [coeff_sum]
  by_cases hi : rows i
  · rw [Finset.sum_eq_single (⟨i,hi⟩ : Subtype rows)]
    · simp [C_mul_monomial]
    · intro j _ hj
      have hne : j.1 ≠ i := fun e => hj (Subtype.ext e)
      simp [C_mul_monomial, hne]
    · simp
  · rw [Finset.sum_eq_zero]
    · exact not_ne_iff.mp fun hne => hi (hs i (mem_support_iff.mpr hne))
    · intro j _
      have hne : j.1 ≠ i := fun e => hi (e ▸ j.2)
      simp [C_mul_monomial, hne]

private theorem read_column (hs : ∀ i ∈ F.support, rows i)
    (g : Grid A B K) (H : MvPolynomial (Fin 4) K) (j : (A × B) × Products.Jet J) :
    (∑ s : Subtype rows, g.columns J H rows j s • F.coeff s.1) =
      (shift (C ∘ g.point j.1) (MvPolynomial.map C H * F)).coeff j.2.1 := by
  conv_rhs => rw [sum_rows hs]
  rw [Finset.mul_sum, map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_left_comm (MvPolynomial.map C H), map_mul, Products.shift_C, coeff_C_mul,
    smul_eq_C_mul, mul_comm (C _), Grid.columns]
  rw [Products.map_coeff_shift (C : K →+* Scalar ι K) (w := C ∘ g.point j.1) (fun _ => rfl),
    map_mul, map_monomial, map_one]

variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]

theorem read_S₁ (hs : ∀ i ∈ F.support, r₁ i)
    (g : Grid A B K) (j : (A × B) × Products.Jet J) :
    (∑ s, g.S₁ J r₁ r₂ j s • pack r₁ r₂ F G s) =
      (shift (C ∘ g.point j.1) F).coeff j.2.1 := by
  have he := read_column hs g 1 j
  rw [map_one, one_mul] at he
  rw [← he]
  simp only [pack, Grid.S₁, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]

theorem read_S₂ (hs : ∀ i ∈ G.support, r₂ i)
    (g : Grid A B K) (j : (A × B) × Products.Jet J) (m e : ℕ) :
    (∑ s, g.S₂ m e J r₁ r₂ j s • pack r₁ r₂ F G s) =
      (shift (C ∘ g.point j.1) (P m (X 0) ^ e * G)).coeff j.2.1 := by
  have he := read_column hs g (P m (X 0) ^ e) j
  rw [map_pow, Products.map_P, map_X] at he
  rw [← he]
  simp only [pack, Grid.S₂, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]

end Singmaster.Growing
