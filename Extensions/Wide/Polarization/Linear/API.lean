module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

/-!
# A graded projection for truncated powers of linear forms
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open MvPolynomial

variable {ι σ : Type} [Fintype ι] [Fintype σ]

/-- The second and fourth moment bounds on the channel rows. -/
structure Moments (A : σ → ι → ℤ) : Prop where
  second (v : ι → ℝ) :
    (∑ b, (∑ i, (A b i : ℝ) * v i)^2) =
      (Fintype.card σ : ℝ) * ∑ i, (v i)^2
  fourth (v : ι → ℝ) :
    (∑ b, (∑ i, (A b i : ℝ) * v i)^4) ≤
      3 * (Fintype.card σ : ℝ) * (∑ i, (v i)^2)^2

/-- The image of an input variable in the channel polynomial ring. -/
def form (K : Type) [CommRing K] (A : σ → ι → ℤ) (i : ι) : MvPolynomial σ K :=
  ∑ b, C (A b i : K) * X b

/-- Projection from the truncated power algebra through degree `D`. -/
structure Project (A : σ → ι → ℤ) (D q p : ℕ) [Fact p.Prime]
    (L : MvPolynomial σ (ZMod p) →ₗ[ZMod p] MvPolynomial ι (ZMod p)) : Prop where
  one : L 1 = 1
  homogeneous {n : ℕ} {F : MvPolynomial σ (ZMod p)} :
    F.IsHomogeneous n → (L F).IsHomogeneous n
  cap (d : σ →₀ ℕ) : (∃ b, q ≤ d b) → L (monomial d 1) = 0
  mul (i : ι) {n : ℕ} {F : MvPolynomial σ (ZMod p)} :
    F.IsHomogeneous n → n < D → L (form (ZMod p) A i * F) = X i * L F

end Singmaster.Polarization.Linear
