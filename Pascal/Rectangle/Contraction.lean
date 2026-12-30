module

public import Pascal.Rectangle.Series

/-!
# Simultaneous contraction of four ordinary columns

All coefficients are taken in a single increment. The local maps on the
four corners therefore give the coefficient of one product of selected
polynomials.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open MvPolynomial Products

variable {K Λ L P R U : Type*} [Field K] {J : ℕ}

def convolution (F : Cols K Λ L J) (G : Cols K Λ P J)
    (H : Cols K Λ R J) (T : Cols K Λ U J) :
    Cuts.Features K Λ (Jet J) L P R U :=
  fun l j a b c d =>
    ((bundle F l a * bundle G l b) * (bundle H l c * bundle T l d)).coeff j.val

def ordinary (z : Λ → Fin 4 → K) (F : L → Poly K) (J : ℕ) : Cols K Λ L J :=
  fun q a => (Cuts.shift (z q.1) (F a)).coeff q.2.val

theorem bundle_agree (z : Λ → Fin 4 → K) (F : L → Poly K) (l : Λ) (a : L) :
    Agree J (bundle (ordinary z F J) l a) (Cuts.shift (z l) (F a)) := by
  intro u hu
  exact coeff_series _ (⟨u,hu⟩ : Jet J)

theorem convolution_eq (z : Λ → Fin 4 → K) (F : L → Poly K) (G : P → Poly K)
    (H : R → Poly K) (T : U → Poly K) (J : ℕ) :
    convolution (ordinary z F J) (ordinary z G J) (ordinary z H J) (ordinary z T J) =
      Cuts.features z (fun j : Jet J => j.val) F G H T := by
  funext l j a b c d
  simp only [convolution, Cuts.features, map_mul]
  exact ((bundle_agree z F l a).mul (bundle_agree z G l b)).mul
    ((bundle_agree z H l c).mul (bundle_agree z T l d)) j.val j.property

variable [Fintype L] [Fintype P] [Fintype R] [Fintype U]

def contract (O : Cuts.Features K Λ (Jet J) L P R U)
    (p : L → K) (q : P → K) (r : R → K) (s : U → K) (l : Λ) (j : Jet J) : K :=
  ∑ a, ∑ b, ∑ c, ∑ d, ((p a * q b) * (r c * s d)) * O l j a b c d

theorem contract_coeff (F : Cols K Λ L J) (G : Cols K Λ P J)
    (H : Cols K Λ R J) (T : Cols K Λ U J)
    (p : L → K) (q : P → K) (r : R → K) (s : U → K) (l : Λ) (j : Jet J) :
    contract (convolution F G H T) p q r s l j =
      ((selected F l p * selected G l q) * (selected H l r * selected T l s)).coeff j.val := by
  simp only [contract, convolution, selected, Finset.sum_mul_sum]
  simp only [coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_mul_mul_comm (C (p a)), mul_mul_mul_comm (C (r c)),
    mul_mul_mul_comm (C (p a) * C (q b)), ← map_mul, ← map_mul, ← map_mul, coeff_C_mul]

/-- Local maps to the same visible label at the four corners and at the
middle tag. A tag-dependent scalar is retained on the resulting blocks. -/
structure Readable (O : Cuts.Features K Λ (Jet J) L P R U)
    (H : Type*) [Fintype Λ] [DecidableEq Λ] [DecidableEq H] where
  left : Λ × H → L → K
  lower : Λ × H → P → K
  right : Λ × H → R → K
  probe : Λ × H → U → K
  middle : Λ × H → Λ → Jet J → K
  formula : ∀ (v : Λ → K) (m a b c d : Λ × H),
    (∑ l, ∑ j, (v l * middle m l j) *
      contract O (left a) (lower b) (right c) (probe d) l j) =
      if m = a ∧ m = b ∧ m = c ∧ m = d then v m.1 else 0

end Singmaster.Rectangle

