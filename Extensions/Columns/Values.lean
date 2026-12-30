module

public import Columns.Critical
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Positivity

/-!
# An integral certificate for critical values

The resultant over the integer polynomial ring specializes to the
critical values over the reals. At every integer argument it also
keeps the divisibility by the derivative, including all multiplicities.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine.Column

open Polynomial

abbrev realPoly (g : ℤ[X]) := g.map (Int.castRingHom ℝ)

def critical (g : ℤ[X]) : ℤ[X] :=
  (g.derivative.map C).resultant (g.map C - C X) g.derivative.natDegree g.natDegree

private theorem shifted_degree {R S : Type} [CommRing R] [CommRing S]
    (g : R[X]) (φ : R →+* S) (u : S) :
    (g.map φ - C u).natDegree ≤ g.natDegree :=
  (natDegree_sub_le _ _).trans (max_le natDegree_map_le (by simp))

private theorem critical_spec {R : Type} [CommRing R] (g : ℤ[X]) (φ : ℤ →+* R) (u : R) :
    (critical g).eval₂ φ u =
      (g.derivative.map φ).resultant (g.map φ - C u) g.derivative.natDegree g.natDegree := by
  let ψ : ℤ[X] →+* R := eval₂RingHom φ u
  have he : ψ.comp C = φ := by
    ext i
    exact eval₂_C φ u
  have hx : ψ X = u := eval₂_X φ u
  unfold critical
  change ψ _ = _
  rw [← resultant_map_map,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map,
    Polynomial.map_map,he,hx]

theorem derivative_dvd (g : ℤ[X]) (hg : g.natDegree ≠ 0) (y : ℤ) :
    g.derivative.eval y ∣ (critical g).eval (g.eval y) := by
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant
    (g.derivative.map C) (g.map C - C X) natDegree_map_le
    (shifted_degree g C (X : ℤ[X])) (Or.inr hg)
  let ψ : ℤ[X] →+* ℤ := evalRingHom (g.eval y)
  have hψ : ψ.comp C = RingHom.id ℤ := by
    ext i
    exact eval_C
  have hx : ψ X = g.eval y := eval_X
  have h := congrArg (fun p : ℤ[X][X] => (p.map ψ).eval y) he
  change ((g.derivative.map C * a + (g.map C - C X) * b).map ψ).eval y =
    ((C (critical g)).map ψ).eval y at h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_map, hψ, hx, map_id, eval_add, eval_mul, eval_sub, eval_C,
    sub_self, zero_mul, add_zero] at h
  exact ⟨(a.map ψ).eval y,h.symm⟩

theorem critical_ne (g : ℤ[X]) (hg : (realPoly g).derivative ≠ 0)
    (hs : (realPoly g).derivative.Splits) {u : ℝ}
    (hu : ∀ z ∈ (realPoly g).derivative.roots, (realPoly g).eval z ≠ u) :
    (realPoly (critical g)).eval u ≠ 0 := by
  have hd : (realPoly g).derivative.natDegree = g.derivative.natDegree := by
    rw [derivative_map]
    exact natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)) _
  rw [eval_map,critical_spec,← derivative_map,← hd,resultant_eq_prod_eval _ _
    _ (shifted_degree g _ _) hs]
  refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg)) ?_
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h
  rw [eval_sub,eval_C] at he
  exact hu z hz (sub_eq_zero.mp he)


/-- After clearing factorials both columns are integral polynomials. -/
def scaled (k m : ℕ) : ℤ[X] := C (m.factorial:ℤ) * descPochhammer ℤ k

theorem scaled_degree (k m : ℕ) : (scaled k m).natDegree = k := by
  rw [scaled,natDegree_C_mul,descPochhammer_natDegree]
  exact_mod_cast Nat.factorial_ne_zero _

theorem scaled_real (k m : ℕ) : realPoly (scaled k m) = C (m.factorial : ℝ) * poly k := by
  simp [realPoly,scaled,Polynomial.map_mul,poly]

theorem scaled_point {k m : ℕ} (hk : 2 ≤ k) (hkm : k < m) :
    ∃ ξ : ℝ, (realPoly (scaled k m)).derivative.eval ξ = 0 ∧
      (realPoly (critical (scaled m k))).eval ((realPoly (scaled k m)).eval ξ) ≠ 0 := by
  obtain ⟨ξ,hξ,he⟩ := exclusive hk hkm
  have hm : 0 < m := by omega
  have hc : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  refine ⟨ξ,?_,critical_ne _ ?_ ?_ ?_⟩
  · rw [scaled_real, derivative_C_mul, eval_mul, hξ, mul_zero]
  · rw [scaled_real,derivative_C_mul]
    exact mul_ne_zero (C_ne_zero.mpr hc) (derivative_nonzero hm)
  · rw [scaled_real, derivative_C_mul]
    exact (Splits.C _).mul (derivative_roots hm).1
  · rw [scaled_real, scaled_real, derivative_C_mul, roots_C_mul _ hc]
    intro z hz eq
    have e := congrArg abs eq
    simp only [eval_mul,eval_C,abs_mul, Nat.abs_cast] at e
    exact (he z hz).ne e

end Singmaster.Affine.Column

