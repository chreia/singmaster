module

public import Pascal.Elimination.Control
public import Mathlib.Algebra.CharP.Invertible

/-!
# Invariant derivatives below the characteristic

A derivative in a base variable of the increment multiplies the next
coefficient by its order. The upper term of the invariant derivation
in the increment variables starts in base degree p-1.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial
variable {p : ℕ} {K : Type*} [CommRing K]

theorem X_pow_dvd [Nontrivial K] (s : Slot) (d : ℕ) (H : Poly K) :
    X s ^ d ∣ H ↔ ∀ k ∈ H.support, d ≤ k s := by
  constructor
  · rintro ⟨q, rfl⟩ k hk
    obtain ⟨i, hi, j, _, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hk)
    rw [support_X_pow] at hi
    obtain rfl := Finset.mem_singleton.mp hi
    simp
  · intro h
    rw [← support_sum_monomial_coeff H]
    apply Finset.dvd_sum
    intro k hk
    rw [X_pow_eq_monomial, monomial_dvd_monomial]
    exact ⟨Or.inr (Finsupp.single_le_iff.mpr (h k hk)), one_dvd _⟩

theorem expand_translate [Fact p.Prime] {R : Type*} [CommRing R] (φ : K →+* R)
    (a : Point K) (u : Point R) (H : Poly K) :
    expandAt p φ u (translate p a H) = expandAt p φ (Contact.add p (φ ∘ a) u) H := by
  rw [expandAt, eval_translate, expandAt, map_add_witt,
    add_associative (Fact.out : p.Prime)]
  rfl

end Singmaster.Contact

noncomputable section
namespace Singmaster.Contact.Direct

open Slot MvPolynomial Elimination
variable {p d : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] {a b : Slot}

theorem shift_D (r : Row a b) (s : Point K) (f : Poly K) :
    translate p s (D p a b f) = D p a b (translate p s f) := by
  rw [← invariant_first r, ← invariant_first r, invariantCoeff, invariantCoeff,
      map_expand, expand_translate]
  have hc : (translate p s).comp C = C := by ext t; simp [translate]
  have hx : (translate p s) ∘ X = Contact.add p (C ∘ s) X := by
    funext i
    simp [translate]
  rw [hc, hx]

theorem expand_D (r : Row a b) (f : Poly K) :
    expandAt p C X (D p a b f) = D p a b (expandAt p C X f) := by
  have he : (translate p (X : Point (Poly K))).comp (MvPolynomial.map C) = expandAt p C X := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [translate, expandAt]
    intro i
    simp [translate, expandAt]
  rw [← he, RingHom.comp_apply, RingHom.comp_apply, ← shift_D r]
  simp [D, pderiv_map]

theorem inv_step [Nontrivial K] (hd : d+1 < p) (f : Poly K) :
    invariantCoeff p (Finsupp.single y d) (D p y w f) =
      invariantCoeff p (Finsupp.single y (d+1)) f * (d+1 : ℕ) := by
  have hz (g : Poly (Poly K)) :
      (X y^(p-1)*g).coeff (Finsupp.single y d) = 0 := by
    apply notMem_support_iff.mp
    intro hm
    have := (X_pow_dvd y (p-1) _).mp (dvd_mul_right (X y^(p-1)) g) _ hm
    simp only [Finsupp.single_eq_same] at this
    omega
  rw [invariantCoeff, invariantCoeff, expand_D (Or.inr ⟨rfl, rfl⟩), D,
      coeff_sub, hz, sub_zero, coeff_pderiv, Finsupp.single_eq_same, Finsupp.single_add]
  simp

/-- The d-th coefficient in the second base direction loses exactly d
units of second-row weight and never increases either upper degree. -/
theorem inv_support [Nontrivial K] [CharP K p] {i : Exponent} {f : Poly K}
    (hd : d < p) (hi : i ∈ (invariantCoeff p (Finsupp.single y d) f).support) :
    ∃ j ∈ f.support, ∀ θ : Point ℕ,
      (θ y*p ≤ θ w → cost θ i + θ y*d ≤ cost θ j) ∧
      (θ y*p = θ w → cost θ i + θ y*d = cost θ j) := by
  induction d generalizing f with
  | zero =>
    rw [Finsupp.single_zero, invariant_zero] at hi
    exact ⟨i, hi, fun θ => by simp⟩
  | succ d ih =>
    have hu : IsUnit ((d+1 : ℕ) : K) :=
      (CharP.isUnit_natCast_iff (Fact.out : p.Prime)).mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hd)
    have hh : i ∈ (invariantCoeff p (Finsupp.single y d) (D p y w f)).support := by
      rw [inv_step hd, mem_support_iff, mul_comm, ← map_natCast C, coeff_C_mul]
      exact fun hz => mem_support_iff.mp hi (hu.mul_right_inj.mp (hz.trans (mul_zero _).symm))
    obtain ⟨j, hj, he⟩ := ih (by omega) hh
    obtain ⟨k, hk, he'⟩ := D_support hj
    refine ⟨k, hk, fun θ => ?_⟩
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨fun h => (Nat.add_le_add_right ((he θ).1 h) _).trans ((he' θ).1 h),
           fun h => by rw [(he θ).2 h, (he' θ).2 h]⟩

theorem cap_inv [Nontrivial K] [CharP K p] {θ : Point ℕ} {a : ℕ} {f : Poly K}
    (h : Cap θ a f) (hd : d < p) (hw : θ y*p ≤ θ w) :
    Cap θ a (invariantCoeff p (Finsupp.single y d) f) := by
  intro i hi
  obtain ⟨j, hj, hcost⟩ := inv_support hd hi
  exact (Nat.le_add_right _ _).trans (((hcost θ).1 hw).trans (h j hj))

end Singmaster.Contact.Direct
end
