module

public import Pascal.Grid.Restrict

/-!
# The linear divisor supplied by a zero orbit
-/

@[expose] public section

noncomputable section

namespace Singmaster.Grid

open MvPolynomial
open Singmaster.Affine (Poly)

variable {K : Type*} [Field K]

/-- Equation of the line through (x,y) parallel to (r,s). -/
def lineFactor (x y r s : K) : Poly K :=
  C s * (X 0 - C x) - C r * (X 1 - C y)

@[simp] theorem atPoint_lineFactor (x y r s u v : K) :
    atPoint u v (lineFactor x y r s) = s * (u - x) - r * (v - y) := by
  simp [lineFactor]

private theorem divides_of_substitution {L : Poly K}
    (φ : Poly K →+* Poly K) (hC : ∀ u, φ (C u) = C u)
    (hX : ∀ i, L ∣ X i - φ (X i)) (f : Poly K) : L ∣ f - φ f := by
  induction f using MvPolynomial.induction_on with
  | C u => rw [hC, sub_self]; exact dvd_zero _
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul, show f * X i - φ f * φ (X i) =
      (f - φ f) * X i + φ f * (X i - φ (X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (hX i) _)

theorem lineFactor_dvd {x y r s : K} {f : Poly K}
    (hne : r ≠ 0 ∨ s ≠ 0) (hz : onLine x y r s f = 0) :
    lineFactor x y r s ∣ f := by
  have aux : ∃ u v : K, u*r + v*s = 1 := by
    rcases hne with hr | hs
    · exact ⟨r⁻¹, 0, by simp [hr]⟩
    · exact ⟨0, s⁻¹, by simp [hs]⟩
  obtain ⟨u,v,huv⟩ := aux
  have hc : (C u * C r + C v * C s : Poly K) = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
  let t : Poly K := C u * (X 0 - C x) + C v * (X 1 - C y)
  let φ := (Polynomial.eval₂RingHom C t).comp (onLine x y r s)
  have hC (a : K) : φ (C a) = C a := by
    simp only [φ, RingHom.comp_apply, onLine_C, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]
  have hX (i : Fin 2) : lineFactor x y r s ∣ X i - φ (X i) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [φ, RingHom.comp_apply, onLine_X₀, map_add, map_mul,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      refine ⟨C v, ?_⟩
      calc
        _ = (X 0 - C x) * (C u * C r + C v * C s) - C r * t := by rw [hc]; ring
        _ = _ := by unfold t lineFactor; ring
    · simp only [φ, RingHom.comp_apply, onLine_X₁, map_add, map_mul,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      refine ⟨-C u, ?_⟩
      calc
        _ = (X 1 - C y) * (C u * C r + C v * C s) - C s * t := by rw [hc]; ring
        _ = _ := by unfold t lineFactor; ring
  have h := divides_of_substitution φ hC hX f
  rwa [show φ f = 0 by simp [φ,hz], sub_zero] at h

/-- If an irreducible polynomial vanishes on a line, every other zero
lies on that same line. The zero direction gives a tautology. -/
theorem zero_parallel {x y r s u v : K} {f : Poly K}
    (hf : Irreducible f) (hz : onLine x y r s f = 0) (ht : atPoint u v f = 0) :
    s * (u-x) = r * (v-y) := by
  by_cases hne : r ≠ 0 ∨ s ≠ 0
  · obtain ⟨g,hg⟩ := lineFactor_dvd hne hz
    have hnu : ¬ IsUnit (lineFactor x y r s) := by
      intro hu
      have hp := (hu.map (atPoint x y)).ne_zero
      exact hp (by simp)
    have hu := (hf.isUnit_or_isUnit hg).resolve_left hnu
    rw [hg, map_mul, atPoint_lineFactor] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (hu.map (atPoint u v)).ne_zero)
  · have hr : r = 0 := by by_contra h; exact hne (Or.inl h)
    have hs : s = 0 := by by_contra h; exact hne (Or.inr h)
    simp [hr,hs]

theorem degree_first_pos {x y u v : K} {f : Poly K}
    (hf : Irreducible f) (hz : atPoint x y f = 0)
    (ht : atPoint u v f = 0) (hy : v ≠ y) : 0 < f.degreeOf 0 := by
  by_contra h
  have hh : (onLine x y 1 0 f).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((degree_horizontal x y f).trans (Nat.le_of_not_gt h))
  have h₀ : (onLine x y 1 0 f).eval 0 = 0 := by
    rw [eval_onLine, mul_zero, mul_zero, add_zero, add_zero, hz]
  have hl : onLine x y 1 0 f = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hh] at h₀ ⊢
    rw [Polynomial.eval_C] at h₀
    rw [h₀, map_zero]
  have hv := zero_parallel hf hl ht
  rw [zero_mul, one_mul] at hv
  exact hy (sub_eq_zero.mp hv.symm)

end Singmaster.Grid
