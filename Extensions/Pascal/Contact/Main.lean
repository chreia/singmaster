module

public import Pascal.Contact.DerivativeBounds

/-!
# Two-slot contact for a pair of growing intervals

The mark set has size h₁h₂, with each hᵢ at most 51/50 of the corresponding
length. The same auxiliary polynomial works at every mark. Its contact identity
is a polynomial identity in the common factor and both quotient coordinates,
so it specializes to every commutative algebra over the prime field.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {p m n h₁ h₂ : ℕ} {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]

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

private abbrev Parameter := Option (Option Slot)

private def parameters (g h : R) (u : Point R) : Parameter → R
  | none => g
  | some none => h
  | some (some s) => u s

/-- The common-factor identity, including specializations to non-reduced algebras.
The nonzero indeterminate corresponding to g is specialized only at the end. -/
theorem ContactAt.specialized [Fact p.Prime]
    {a : Point (ZMod p)} {f : Poly (ZMod p)} (hf : ContactAt p a f)
    (φ : ZMod p →+* R) (g h : R) (u : Point R) (i j : Exponent)
    (hi : cost (slotWeight p) i ≤ p) (hj : cost (slotWeight p) j ≤ 8*p) :
    g^(382*p) ∣ (expandAt p φ (add p (φ ∘ a) (mul p g h u)) (invariantCoeff p j f)).coeff i := by
  let ψ : MvPolynomial Parameter (ZMod p) →+* R := eval₂Hom φ (parameters g h u)
  have hd := ContactAt.derivative hf (R := MvPolynomial Parameter (ZMod p)) C
    (X none) (X (some none)) (X_ne_zero _) (fun s => X (some (some s))) i j hi hj
  have hs := map_dvd ψ hd
  have hφ : ψ.comp C = φ := by ext t; exact eval₂Hom_C _ _ _
  have ha : ψ ∘ (C ∘ a) = φ ∘ a := by funext s; exact eval₂Hom_C _ _ _
  have hu : ψ ∘ (fun s => X (some (some s))) = u := by funext s; exact eval₂Hom_X' _ _ _
  rw [map_pow, map_expand, map_add_witt, map_mul_witt, hφ, ha, hu] at hs
  simp only [ψ, eval₂Hom_X', parameters] at hs
  exact hs

/-- A nonzero scalar polynomial with bounded support and simultaneous contact for
all invariant derivatives of weight at most 8p. The evaluation increment runs
through weight p, with vanishing order 382p in the common base g. -/
theorem exists_derivative_contact [Fact p.Prime]
    (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    (h₁p : 0 < h₁) (h₂p : 0 < h₂) (hh₁ : 50*h₁ ≤ 51*m) (hh₂ : 50*h₂ ≤ 51*n)
    (marks : Marks h₁ h₂ → Point (ZMod p)) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Bounds p m n f ∧
      ∀ j : Exponent, Bounds p m n (invariantCoeff p j f) ∧
      (cost (slotWeight p) j ≤ 8*p → ∀ (b : Marks h₁ h₂) {R : Type} [CommRing R]
        (φ : ZMod p →+* R) (g h : R) (u : Point R) (i : Exponent),
        cost (slotWeight p) i ≤ p →
        g^(382*p) ∣ (expandAt p φ (add p (φ ∘ marks b) (mul p g h u))
          (invariantCoeff p j f)).coeff i) := by
  obtain ⟨f, hf, hb, ha⟩ := exists_contact hm hn h₁p h₂p hh₁ hh₂ marks
  refine ⟨f, hf, hb, fun j => ⟨hb.invariant j, ?_⟩⟩
  intro hj b R _ φ g h u i hi
  exact ContactAt.specialized (ha b) φ g h u i j hi hj

end Singmaster.Contact

