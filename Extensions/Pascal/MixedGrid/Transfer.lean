module

public import Pascal.Grid.Transfer

/-!
# Rectangular transfer on a short family of translates

The two grid lengths are M and 2M. Both coordinate degrees of the
eliminant are controlled by M, while the shifts use only M/200 as scale.
-/

@[expose] public section

noncomputable section

namespace Singmaster.MixedGrid

open Affine (Poly axis rect good separated)
open Grid (shiftBox translate)

variable {K : Type*} [Field K] {τ : Type*}

structure Transfer (B M D : ℕ) (T : Finset τ) (φ : τ → K × K) (f : Poly K) where
  A : Poly K
  H₀ : Poly K
  H₁ : Poly K
  H : ↥(shiftBox (M/200) (M/200)) → Poly K
  identity : A = H₀ * axis K 0 M (2*D) + H₁ * axis K 1 (2*M) (2*D) -
    ∑ z, H z * translate z.val f
  degree_left : A.degreeOf 0 ≤ 3 * B * M
  degree_right : A.degreeOf 1 ≤ 3 * B * M
  nonvanishing : good T φ A
  bound : ∀ z, H z ∈ rect K 0 1 ((2*D+4*B)*M) ((4*D+4*B)*M)
  bound₀ : H₀ ∈ rect K 0 1 ((2*D+4*B)*M) ((4*D+4*B)*M)
  bound₁ : H₁ ∈ rect K 0 1 ((2*D+4*B)*M) ((4*D+4*B)*M)

variable {B M : ℕ} {T : Finset τ} {φ : τ → K × K} [Fintype K] {f : Poly K}

/-- Assemble the affine identity once separation is known. -/
theorem transfer (D : ℕ) (hf : f ≠ 0)
    (hf₁ : f.degreeOf 0 ≤ B*M) (hf₂ : f.degreeOf 1 ≤ B*M)
    (hsep : separated M (2*M) T φ
      (fun z : ↥(shiftBox (M/200) (M/200)) => translate z.val f))
    (hcard : 2*(B*M)*(B*M)+2*(B*M)+2*(B*M) < Fintype.card K)
    (hT : T.card < Fintype.card K) (hg : good T φ (axis K 0 M (2*D))) :
    Nonempty (Transfer B M D T φ f) := by
  have hne : ∃ z : ↥(shiftBox (M/200) (M/200)), translate z.val f ≠ 0 :=
    ⟨⟨(0,0), by simp⟩, (Grid.translate_ne_zero _).mpr hf⟩
  have hd (z : ↥(shiftBox (M/200) (M/200))) :
      (translate z.val f).degreeOf 0 ≤ B*M ∧ (translate z.val f).degreeOf 1 ≤ B*M := by
    simpa only [Grid.degreeOf_translate] using And.intro hf₁ hf₂
  obtain ⟨A,H₀,H₁,H,he,ha,hb,hg',hh,hh₀,hh₁⟩ :=
    Affine.transfer hne hsep hd hcard hT hg
  have e₀ : 2*D*M+4*(B*M) = (2*D+4*B)*M := by ring
  have e₁ : 2*D*(2*M)+4*(B*M) = (4*D+4*B)*M := by ring
  rw [e₀, e₁] at hh hh₀ hh₁
  exact ⟨⟨A,H₀,H₁,H,he, by simpa only [Nat.mul_assoc] using ha,
    by simpa only [Nat.mul_assoc] using hb,hg',hh,hh₀,hh₁⟩⟩

end Singmaster.MixedGrid
