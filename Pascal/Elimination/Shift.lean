module

public import Pascal.Elimination.Base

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

variable [Fact p.Prime]

theorem translate_baseLift [CharP K p] (u : Point K) (B : Plane K) :
    translate p u (baseLift p B) =
      baseLift p (shiftPlane ((u x)^p) ((u y)^p) B) := by
  have h : (translate p u).comp (baseLift p) =
      (baseLift p).comp (shiftPlane ((u x)^p) ((u y)^p)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [translate, baseLift, shiftPlane]
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        simp [translate, baseLift, shiftPlane, add, point, add_pow_char]
  exact DFunLike.congr_fun h B

theorem translate_baseLift_zmod (u : Point (ZMod p)) (B : Plane (ZMod p)) :
    translate p u (baseLift p B) = baseLift p (shiftPlane (u x) (u y) B) := by
  have fixed (t : ZMod p) : t^p = t := by
    change frobenius (ZMod p) p t = t
    rw [← ZMod.natCast_zmod_val t, map_natCast]
  rw [translate_baseLift, fixed, fixed]

end Singmaster.Contact.Elimination

end
