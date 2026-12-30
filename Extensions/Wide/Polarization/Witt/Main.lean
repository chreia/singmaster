module

public import Wide.Polarization.Witt.Projection
public import Wide.Polarization.Linear.Main

/-!
# Two-slot polarization over sufficiently large prime fields
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ : Type} [Fintype ι] [Fintype σ] {A : σ → ι → ℤ}
    {D q p : ℕ}

/-- A pair of ordinary graded projections suffices at any prime exceeding D. -/
theorem of_projections [Fact p.Prime] (hp : D < p)
    {V U : MvPolynomial σ (ZMod p) →ₗ[ZMod p] MvPolynomial ι (ZMod p)}
    (hV : Linear.Project A D q p V) (hU : Linear.Project A (D*p) (q*p) p U) :
    ∃ T : Scalar ι (ZMod p) →ₗ[ZMod p] Scalar σ (ZMod p), Polarizes A (D*p) q p T := by
  obtain ⟨W,hW⟩ := triangular_exists A p
  exact ⟨_, (project_retracts hW hV hU).polarizes hW
    (Nat.mul_lt_mul_of_pos_right hp (Fact.out : p.Prime).pos)⟩

/-- The moment bounds give an extension preserving every translated Witt jet
through the stated total weight, with a strict aperture in each channel. -/
theorem extension [Nonempty σ] (h : Linear.Moments A) (hq : 2 ≤ q)
    (hd : 100*D ≤ Fintype.card σ*q) : Extension A D q := by
  obtain ⟨P,hP⟩ := h.projections hq hd
  refine ⟨max P (D+1), fun p _ hp => ?_⟩
  obtain ⟨V,U,hV,hU⟩ := hP p (le_of_max_le_left hp)
  exact of_projections (le_of_max_le_right hp) hV hU

end Singmaster.Polarization.Witt

