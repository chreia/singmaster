module

public import Pascal.Elimination.Base
public import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Base powers under translation

Translation of both Witt inputs acts on the bivariate eliminant by the
ordinary translation of their base slots, with the constants raised to p.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p : ℕ}

/-- Ordinary translation by a pair of field elements. -/
def shiftPlane (u v : K) : Plane K →+* Plane K :=
  eval₂Hom C (fun i => C (if i = 0 then u else v) + X i)

theorem shiftPlane_injective (u v : K) : Function.Injective (shiftPlane u v) := by
  have h : (shiftPlane (-u) (-v)).comp (shiftPlane u v) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [shiftPlane]
    · intro i
      by_cases hi : i = 0 <;> simp [shiftPlane, hi]
  exact Function.LeftInverse.injective (show Function.LeftInverse
    (shiftPlane (-u) (-v)) (shiftPlane u v) from fun f => DFunLike.congr_fun h f)

theorem baseLift_injective (hp : 0 < p) : Function.Injective (baseLift (K := K) p) := by
  let ψ : Poly K →+* Plane K := eval₂Hom C (point (X 0) (X 1) 0 0)
  have h : ψ.comp (baseLift p) = (expand p (σ := Fin 2) (R := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ψ, baseLift]
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [ψ, point]
  intro f g he
  apply expand_injective hp
  exact (DFunLike.congr_fun h f).symm.trans ((congrArg ψ he).trans (DFunLike.congr_fun h g))

variable [Fact p.Prime]

theorem translate_baseLift [CharP K p] (u : Point K) (B : Plane K) :
    translate p u (baseLift p B) =
      baseLift p (shiftPlane ((u x)^p) ((u y)^p) B) := by
  have h : (translate p u).comp (baseLift p) =
      (baseLift p).comp (shiftPlane ((u x)^p) ((u y)^p)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [translate,baseLift,shiftPlane]
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        simp [translate, baseLift, shiftPlane, add, point, add_pow_char]
  exact DFunLike.congr_fun h B

theorem translate_baseLift_ne [CharP K p] (u : Point K) {B : Plane K} (hne : B ≠ 0) :
    translate p u (baseLift p B) ≠ 0 := by
  rw [translate_baseLift]
  intro h
  have h' := baseLift_injective (Fact.out : p.Prime).pos
    (h.trans (map_zero (baseLift p)).symm)
  exact hne (shiftPlane_injective _ _ (h'.trans (map_zero (shiftPlane _ _)).symm))

theorem translate_baseLift_zmod (u : Point (ZMod p)) (B : Plane (ZMod p)) :
    translate p u (baseLift p B) = baseLift p (shiftPlane (u x) (u y) B) := by
  have fixed (t : ZMod p) : t^p = t := by
    change frobenius (ZMod p) p t = t
    rw [← ZMod.natCast_zmod_val t, map_natCast]
  rw [translate_baseLift, fixed, fixed]

end Singmaster.Contact.Elimination

end
