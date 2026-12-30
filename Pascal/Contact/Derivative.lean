module

public import Pascal.Contact.Jets

/-!
# Witt expansion and specialization
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]

/-- Taylor expansion at a Witt point after extending the coefficient ring. -/
noncomputable def expandAt (p : ℕ) (φ : K →+* R) (u : Point R) : Poly K →+* Poly R :=
  eval₂Hom (C.comp φ) (add p (C ∘ u) X)

/-- The coefficient of a Witt increment at a variable center. -/
noncomputable def invariantCoeff (p : ℕ) (i : Exponent) (f : Poly K) : Poly K :=
  (expandAt p C X f).coeff i

theorem map_expand (p : ℕ) (φ : K →+* R) (ψ : R →+* S) (u : Point R)
    (f : Poly K) (i : Exponent) :
    ψ ((expandAt p φ u f).coeff i) =
      (expandAt p (ψ.comp φ) (ψ ∘ u) f).coeff i := by
  have he : (MvPolynomial.map ψ).comp (expandAt p φ u) =
      expandAt p (ψ.comp φ) (ψ ∘ u) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, expandAt, eval₂Hom_C, map_C]
    · intro s
      cases s <;> simp only [RingHom.comp_apply, expandAt, eval₂Hom_X', add, point,
        Function.comp_apply, map_add, map_carry, map_C, map_X]
  rw [← coeff_map]
  exact congrArg (fun t : Poly S => t.coeff i) (DFunLike.congr_fun he f)

end Singmaster.Contact
