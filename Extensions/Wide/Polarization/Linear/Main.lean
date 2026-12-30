module

public import Wide.Polarization.Linear.Integral
public import Wide.Polarization.Linear.Projection
public import Wide.Polarization.Linear.Lift

/-!
# Simultaneous graded projections

The moment estimates give a common prime threshold for the low-degree
Laplacians. Their invertibility yields the ordinary projection, and
splitting exponents into residues supplies the projection at scale p.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open Finset MvPolynomial
open scoped Classical

variable {ι σ : Type} [Fintype ι] [Fintype σ] [Nonempty σ]
    {D q : ℕ} {A : σ → ι → ℤ}

/-- The moment bounds yield simultaneous graded projections at both scales.
The prime threshold depends only on the integer array and the two cutoffs. -/
theorem Moments.projections (h : Moments A) (hq : 2 ≤ q)
    (hd : 100*D ≤ Fintype.card σ*q) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
      ∃ L L' : MvPolynomial σ (ZMod p) →ₗ[ZMod p] MvPolynomial ι (ZMod p),
        Project A D q p L ∧ Project A (D*p) (q*p) p L' := by
  obtain ⟨P,hP⟩ := h.injective_through hq hd
  refine ⟨P,fun p _ hp => ?_⟩
  obtain ⟨L,hL⟩ := exists_project (by omega) (hP p hp)
  by_cases hD : 0 < D
  · obtain ⟨L',hL'⟩ := hL.lift (hL.independent hD)
    exact ⟨L,L',hL,hL'⟩
  have hqp : 0 < q*p := Nat.mul_pos (by omega) (Fact.out : p.Prime).pos
  have hzero : D*p = 0 := by rw [show D = 0 by omega, zero_mul]
  obtain ⟨L',hL'⟩ := exists_project (A := A) (D := D*p) (p := p) hqp (by
    intro n hn
    omega)
  exact ⟨L,L',hL,hL'⟩

end Singmaster.Polarization.Linear
