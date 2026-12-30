module

public import Pascal.Rectangle.Lower

/-!
# The ideal fourth corner

Replacing the probe by an order basis leaves the other three factors
unchanged. The selected order can be strictly below the order on the
middle tag.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open MvPolynomial Products

variable {K Λ L P R : Type*} [Field K] [Fintype Λ] [DecidableEq Λ] {J : ℕ}

def indicator (K Λ : Type*) [Field K] [DecidableEq Λ] (J : ℕ) :
    Cols K Λ (Λ × Jet J) J :=
  fun i j => if i = j then 1 else 0

theorem indicator_independent (K Λ : Type*) [Field K] [Fintype Λ] [DecidableEq Λ] (J : ℕ) :
    LinearIndependent K (indicator K Λ J) := by
  have h : indicator K Λ J = ⇑(Pi.basisFun K (Λ × Jet J)) := by
    funext i j
    simp [indicator, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [h]
  exact (Pi.basisFun K _).linearIndependent

omit [Fintype Λ] in
theorem indicator_coeff (l : Λ) (q : Λ × Jet J) (u : Exp4) (hu : u.degree ≤ J) :
    (bundle (indicator K Λ J) l q).coeff u =
      if l = q.1 ∧ u = q.2.val then 1 else 0 := by
  let i : Jet J := ⟨u,hu⟩
  change (series (fun j : Jet J => indicator K Λ J (l,j) q)).coeff i.val = _
  rw [coeff_series]
  simp only [indicator, Prod.ext_iff, Subtype.ext_iff, i]

omit [Fintype Λ] in
theorem ideal_formula (z : Λ → Fin 4 → K) (F : L → Poly K)
    (G : P → Poly K) (H : R → Poly K)
    (l : Λ) (j : Jet J) (a : L) (b : P) (c : R) (q : Λ × Jet J) :
    convolution (ordinary z F J) (ordinary z G J) (ordinary z H J) (indicator K Λ J)
      l j a b c q =
    ∑ u ∈ Finset.antidiagonal j.val, (Cuts.shift (z l) (F a * G b * H c)).coeff u.1 *
      if l = q.1 ∧ u.2 = q.2.val then 1 else 0 := by
  have h := ((bundle_agree (J := J) z F l a).mul (bundle_agree z G l b)).mul
    (bundle_agree z H l c)
  rw [convolution, ← mul_assoc, coeff_mul]
  apply Finset.sum_congr rfl
  intro u hu
  have hq := Finset.mem_antidiagonal.mp hu
  have hs := j.property
  rw [← hq, map_add] at hs
  rw [h u.1 (by omega), indicator_coeff l q u.2 (by omega), map_mul, map_mul]

theorem ideal_readable [Infinite K] [Fintype L] [Fintype P] [Fintype R]
    {F : Cols K Λ L J} {G : Cols K Λ P J} {H : Cols K Λ R J}
    (hF : LinearIndependent K F) (hG : LinearIndependent K G) (hH : LinearIndependent K H) :
    Nonempty (Readable (convolution F G H (indicator K Λ J)) (Jet (J/4))) :=
  readable_of_independent hF hG hH (indicator_independent K Λ J)

end Singmaster.Rectangle

