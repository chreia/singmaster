module

public import Pascal.Grid.LineFactor

/-!
# Translations and their parallel zero sets
-/

@[expose] public section

noncomputable section

namespace Singmaster.Grid

open MvPolynomial
open Singmaster.Affine (Poly)

variable {K : Type*} [Field K]

/-- Substitution by adding the stated vector to the variables. -/
def shift (r s : K) : Poly K →+* Poly K :=
  eval₂Hom C (xy (X 0 + C r) (X 1 + C s))

@[simp] theorem shift_C (r s t : K) : shift r s (C t) = C t := eval₂Hom_C _ _ _
@[simp] theorem shift_X₀ (r s : K) : shift r s (X 0) = X 0 + C r := eval₂Hom_X' _ _ _
@[simp] theorem shift_X₁ (r s : K) : shift r s (X 1) = X 1 + C s := eval₂Hom_X' _ _ _

theorem atPoint_shift (x y r s : K) (f : Poly K) :
    atPoint x y (shift r s f) = atPoint (x+r) (y+s) f := by
  have he : (atPoint x y).comp (shift r s) = atPoint (x+r) (y+s) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  exact DFunLike.congr_fun he f

@[simp] theorem shift_zero (f : Poly K) : shift 0 0 f = f := by
  have he : shift (0 : K) 0 = RingHom.id (Poly K) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  exact DFunLike.congr_fun he f

theorem shift_shift (r s u v : K) (f : Poly K) :
    shift r s (shift u v f) = shift (r+u) (s+v) f := by
  have he : (shift r s).comp (shift u v) = shift (r+u) (s+v) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [add_assoc]
  exact DFunLike.congr_fun he f

/-- Translation acts by a ring automorphism. -/
def shiftEquiv (r s : K) : Poly K ≃+* Poly K where
  toFun := shift r s
  invFun := shift (-r) (-s)
  left_inv f := by simp [shift_shift]
  right_inv f := by simp [shift_shift]
  map_mul' := map_mul _
  map_add' := map_add _

theorem irreducible_shift {f : Poly K} (hf : Irreducible f) (r s : K) :
    Irreducible (shift r s f) :=
  Irreducible.map (shiftEquiv r s) hf

/-- The translated polynomial in the common-factor hypothesis. -/
def translate (z : ℕ × ℕ) (f : Poly K) : Poly K :=
  shift (-(z.1 : K)) (-(z.2 : K)) f

@[simp] theorem translate_zero (f : Poly K) : translate (0,0) f = f := by
  simp [translate]

theorem shift_dvd_of_dvd_translate {q f : Poly K} {z : ℕ × ℕ}
    (h : q ∣ translate z f) : shift (z.1 : K) (z.2 : K) q ∣ f := by
  obtain ⟨g,hg⟩ := h
  refine ⟨shift (z.1 : K) (z.2 : K) g, ?_⟩
  rw [← map_mul, ← hg]
  simp [translate, shift_shift]

/-- Divisibility between two translates propagates a zero through their
difference. Only the resulting zero orbit is needed. -/
theorem orbit_of_dvd {x y r s u v : K} {f : Poly K} (hz : atPoint x y f = 0)
    (hd : shift r s f ∣ shift u v f) (n : ℕ) :
    atPoint (x + (u-r) * n) (y + (v-s) * n) f = 0 := by
  obtain ⟨g,hg⟩ := hd
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have he := congrArg (atPoint (x + (u-r)*n - r) (y + (v-s)*n - s)) hg
    rw [map_mul, atPoint_shift, atPoint_shift, sub_add_cancel, sub_add_cancel,
      ih, zero_mul] at he
    rw [Nat.cast_succ, show x + (u-r) * (n+1 : K) = x + (u-r)*n - r + u by ring,
      show y + (v-s) * (n+1 : K) = y + (v-s)*n - s + v by ring]
    exact he

theorem degree_shift_pos {x y u v : K} {f : Poly K}
    (hf : Irreducible f) (hz : atPoint x y f = 0) (ht : atPoint u v f = 0)
    (hy : v ≠ y) (r s : K) : 0 < (shift r s f).degreeOf 0 := by
  apply degree_first_pos (irreducible_shift hf r s)
    (x := x-r) (y := y-s) (u := u-r) (v := v-s)
  · rw [atPoint_shift, sub_add_cancel, sub_add_cancel, hz]
  · rw [atPoint_shift, sub_add_cancel, sub_add_cancel, ht]
  · exact fun h => hy (sub_left_inj.mp h)

theorem same_constant_of_dvd {p : ℕ} [CharP K p]
    {x y u v r s r' s' : K} {f : Poly K}
    (hf : Irreducible f) (hdeg : f.degreeOf 0 + f.degreeOf 1 < p)
    (hz : atPoint x y f = 0) (ht : atPoint u v f = 0)
    (hd : shift r s f ∣ shift r' s' f) :
    (v-y)*r + (x-u)*s = (v-y)*r' + (x-u)*s' := by
  have ho := onLine_eq_zero_of_orbit hdeg (orbit_of_dvd hz hd)
  have hpar := zero_parallel hf ho ht
  calc
    _ = (v-y)*r' + (x-u)*s' + (s'-s)*(u-x) - (r'-r)*(v-y) := by ring
    _ = _ := by rw [hpar, add_sub_cancel_right]

end Singmaster.Grid
