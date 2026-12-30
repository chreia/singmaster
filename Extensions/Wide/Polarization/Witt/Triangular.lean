module

public import Wide.Polarization.Witt.Shape

/-!
# Triangular substitution on distribution polynomials
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ : Type} [Fintype ι] [Fintype σ] {p : ℕ} [Fact p.Prime]

/-- The positive generators have an extra degree-p term in the base generators. -/
def symbol (A : σ → ι → ℤ) (W : ι → MvPolynomial σ (ZMod p)) :
    ι × Bool → Scalar σ (ZMod p)
  | (i,false) => slot false (Linear.form (ZMod p) A i)
  | (i,true) => slot true (Linear.form (ZMod p) A i) + slot false (W i)

def push (A : σ → ι → ℤ) (W : ι → MvPolynomial σ (ZMod p)) :
    Scalar ι (ZMod p) →ₐ[ZMod p] Scalar σ (ZMod p) :=
  aeval (symbol A W)

structure Triangular (A : σ → ι → ℤ) (W : ι → MvPolynomial σ (ZMod p)) : Prop where
  homogeneous (i : ι) : (W i).IsHomogeneous p
  symbol_rep (j : ι × Bool) : Represents A p j (symbol A W j)

theorem triangular_exists (A : σ → ι → ℤ) (p : ℕ) [Fact p.Prime] :
    ∃ W : ι → MvPolynomial σ (ZMod p), Triangular A W := by
  have ht (i : ι) : ∃ w : MvPolynomial σ (ZMod p), w.IsHomogeneous p ∧
      Represents A p (i,true) (slot true (Linear.form (ZMod p) A i) + slot false w) := by
    obtain ⟨V,hV⟩ := exists_representation A p (i,true)
    obtain ⟨w,hw,h⟩ := hV.top
    exact ⟨w,hw,h ▸ hV⟩
  choose W hW hT using ht
  refine ⟨W,hW,?_⟩
  rintro ⟨i,b⟩
  cases b
  · obtain ⟨V,hV⟩ := exists_representation A p (i,false)
    rw [symbol, ← hV.base]
    exact hV
  · exact hT i

variable {A : σ → ι → ℤ} {W : ι → MvPolynomial σ (ZMod p)}

omit [Fintype ι] in
@[simp] theorem push_X (j : ι × Bool) : push A W (X j) = symbol A W j := aeval_X _ _

omit [Fintype ι] in
@[simp] theorem push_C (a : ZMod p) : push A W (C a) = C a := aeval_C _ _

theorem Triangular.graded (h : Triangular A W) {D : Scalar ι (ZMod p)} {n : ℕ}
    (hd : D.IsWeightedHomogeneous (weight p) n) :
    (push A W D).IsWeightedHomogeneous (weight p) n := by
  apply (plain _ _).subst hd
  · intro a
    change (push A W (C a)).IsWeightedHomogeneous (weight p) 0
    rw [push_C]
    exact isWeightedHomogeneous_C _ _
  · intro j
    change (push A W (X j)).IsWeightedHomogeneous (weight p) (weight p j)
    rw [push_X]
    exact (h.symbol_rep j).homog

theorem Triangular.op_restrict (h : Triangular A W)
    (D : Scalar ι (ZMod p)) (F : Scalar σ (ZMod p)) :
    op p D (restrictAt (code A p) F) = restrictAt (code A p) (op p (push A W D) F) := by
  induction D using MvPolynomial.induction_on generalizing F with
  | C => simp [smul_eq_C_mul]
  | add D E hD hE => simp only [map_add, LinearMap.add_apply, hD, hE]
  | mul_X D j hD =>
    rw [op_mul, (h.symbol_rep j).restrict, hD, map_mul, push_X, op_mul]

theorem Triangular.pair_restrict (h : Triangular A W)
    (D : Scalar ι (ZMod p)) (F : Scalar σ (ZMod p)) :
    score p D (restrictAt (code A p) F) = score p (push A W D) F := by
  rw [score_apply, h.op_restrict, constantCoeff_restrict, score_apply]

end Singmaster.Polarization.Witt

