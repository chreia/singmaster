module

public import Pascal.Contact.Determinant
public import Mathlib.Algebra.Field.ZMod

/-!
# Contact after two increments

The two copies of the four slots encode the evaluation increment and the
increment used to extract invariant derivatives. Scaling both by the square
of the common base preserves the full determinant contact. Extracting any
coefficient of weight at most 9p then costs at most 18p.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {p m n h₁ h₂ : ℕ} {K R : Type*} [CommRing K] [CommRing R]

section Scaling

variable {I : Type*}

/-- Scaling each variable by the corresponding power of g. -/
noncomputable def diagonal (θ : I → ℕ) (g : R) :
    MvPolynomial I R →+* MvPolynomial I R :=
  eval₂Hom C (fun i => C (g^(θ i))*X i)

def indexWeight (θ : I → ℕ) (i : I →₀ ℕ) : ℕ :=
  i.sum (fun s e => θ s * e)

theorem diagonal_monomial (θ : I → ℕ) (g : R) (i : I →₀ ℕ) (a : R) :
    diagonal θ g (monomial i a) = C (g^(indexWeight θ i)) * monomial i a := by
  rw [diagonal, eval₂Hom_monomial, monomial_eq]
  simp only [Finsupp.prod, indexWeight, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    ← map_pow, ← pow_mul, ← map_prod, Finset.prod_pow_eq_pow_sum]
  ring

theorem diagonal_coeff (θ : I → ℕ) (g : R) (f : MvPolynomial I R) (i : I →₀ ℕ) :
    (diagonal θ g f).coeff i = g^(indexWeight θ i)*f.coeff i := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff f, map_sum, coeff_sum]
  conv_rhs => arg 2; rw [← support_sum_monomial_coeff f, coeff_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [diagonal_monomial, coeff_C_mul, coeff_monomial]
  split
  next he => rw [he]
  next => simp

end Scaling

abbrev Increment := Slot ⊕ Slot
abbrev Jet (R : Type*) [CommRing R] := MvPolynomial Increment R

def slotWeight (p : ℕ) : Point ℕ := point 1 1 p p

def incrementWeight (p : ℕ) : Increment → ℕ :=
  Sum.elim (slotWeight p) (slotWeight p)

def jetWeight (p : ℕ) (i : Increment →₀ ℕ) : ℕ := indexWeight (incrementWeight p) i

noncomputable def delta : Point (Jet R) := fun i => X (Sum.inl i)
noncomputable def xi : Point (Jet R) := fun i => X (Sum.inr i)

noncomputable def jet (p : ℕ) (φ : K →+* R) (u : Point R) : Poly K →+* Jet R :=
  eval₂Hom (C.comp φ) (add p (add p (C ∘ u) delta) xi)

theorem scale_delta (p : ℕ) (g : R) :
    diagonal (incrementWeight p) (g^2) ∘ delta = scale p (C g) delta := by
  funext i
  cases i <;> simp only [Function.comp_apply, diagonal, delta, eval₂Hom_X', scale, point,
    incrementWeight, Sum.elim_inl, slotWeight, pow_one, pow_mul, map_pow]

theorem scale_xi (p : ℕ) (g : R) :
    diagonal (incrementWeight p) (g^2) ∘ xi = scale p (C g) xi := by
  funext i
  cases i <;> simp only [Function.comp_apply, diagonal, xi, eval₂Hom_X', scale, point,
    incrementWeight, Sum.elim_inr, slotWeight, pow_one, pow_mul, map_pow]

theorem scale_jet (p : ℕ) (φ : K →+* R) (g : R) (u : Point R) (f : Poly K) :
    diagonal (incrementWeight p) (g^2) (jet p φ u f) =
      eval₂Hom (C.comp φ)
        (add p (add p (C ∘ u) (scale p (C g) delta)) (scale p (C g) xi)) f := by
  have he : (diagonal (incrementWeight p) (g^2)).comp (jet p φ u) =
      eval₂Hom (C.comp φ)
        (add p (add p (C ∘ u) (scale p (C g) delta)) (scale p (C g) xi)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, jet, diagonal, eval₂Hom_C]
    · intro i
      simp only [RingHom.comp_apply, jet, eval₂Hom_X']
      have ht : diagonal (incrementWeight p) (g^2) ∘ (C ∘ u) = C ∘ u := by
        funext s
        simp only [Function.comp_apply, diagonal, eval₂Hom_C]
      change (diagonal (incrementWeight p) (g^2) ∘ add p (add p (C ∘ u) delta) xi) i = _
      rw [map_add_witt, map_add_witt, ht, scale_delta, scale_xi]
  exact DFunLike.congr_fun he f

/-- The scaled double increment can be absorbed into the quotient coordinates. -/
theorem Primary.scaled [Fact p.Prime] {a : Point K} {f : Poly K} (hf : Primary p a f)
    {R : Type} [CommRing R] [CharP R p] (φ : K →+* R) (g h : R) (u : Point R) :
    (C g : Jet R)^(400*p) ∣ diagonal (incrementWeight p) (g^2)
      (jet p φ (add p (φ ∘ a) (mul p g h u)) f) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨v, hv⟩ := absorb (p := p) (C g : Jet R) (C h) (C ∘ u) delta
  obtain ⟨v', hv'⟩ := absorb (p := p) (C g : Jet R) (C h) v xi
  rw [scale_jet, map_add_witt, map_mul_witt, add_associative hp _ _ (scale p (C g) delta),
    hv, add_associative hp, hv']
  exact hf (C.comp φ) (C g) (C h) v'

/-- Joint contact through two increments of total weight at most 9p. -/
def ContactAt (p : ℕ) (a : Point K) (f : Poly K) : Prop :=
  ∀ {R : Type} [CommRing R] [IsDomain R] [CharP R p] (φ : K →+* R)
    (g h : R), g ≠ 0 → ∀ (u : Point R) (i : Increment →₀ ℕ),
    jetWeight p i ≤ 9*p →
    g^(382*p) ∣ (jet p φ (add p (φ ∘ a) (mul p g h u)) f).coeff i

theorem Primary.contact [Fact p.Prime] {a : Point K} {f : Poly K}
    (hf : Primary p a f) : ContactAt p a f := by
  intro R _ _ _ φ g h hg u i hi
  obtain ⟨q, hq⟩ := hf.scaled φ g h u
  have he := congrArg (fun P : Jet R => P.coeff i) hq
  simp only [diagonal_coeff, ← map_pow, coeff_C_mul, ← pow_mul] at he
  have hl : 2 * indexWeight (incrementWeight p) i + 382*p ≤ 400*p := by
    unfold jetWeight at hi
    omega
  apply (mul_dvd_mul_iff_left (pow_ne_zero (2 * indexWeight (incrementWeight p) i) hg)).mp
  rw [← pow_add, he]
  exact dvd_mul_of_dvd_left (pow_dvd_pow g hl) _

/-- For each prime there is a single nonzero four-variable polynomial with
the required weight bounds and contact at every marked point. -/
theorem exists_contact [Fact p.Prime]
    (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    (h₁p : 0 < h₁) (h₂p : 0 < h₂) (hh₁ : 50*h₁ ≤ 51*m) (hh₂ : 50*h₂ ≤ 51*n)
    (marks : Marks h₁ h₂ → Point (ZMod p)) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Bounds p m n f ∧ ∀ a, ContactAt p (marks a) f := by
  obtain ⟨f, hf, hb, ha⟩ :=
    exists_primary (p := p) (Fact.out (p := p.Prime)).pos hm hn h₁p h₂p hh₁ hh₂ marks
  exact ⟨f, hf, hb, fun a => Primary.contact (ha a)⟩

end Singmaster.Contact

