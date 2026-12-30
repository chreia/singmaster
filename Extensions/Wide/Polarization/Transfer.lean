module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Injectivity of an integral matrix after reduction
-/

@[expose] public section

namespace Singmaster.Polarization

/-- Every prime larger than the absolute determinant preserves injectivity. -/
theorem mulVec_injective_large_primes {B : Type} [Fintype B] (A : Matrix B B ℤ)
    (h : Function.Injective (Matrix.mulVec (A.map (Int.castRingHom ℝ)))) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
      Function.Injective (Matrix.mulVec (A.map (Int.castRingHom (ZMod p)))) := by
  classical
  have hd : A.det ≠ 0 := by
    have hr : (A.det : ℝ) ≠ 0 := by
      rw [Int.cast_det]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp h)).ne_zero
    exact fun hz => hr (Int.cast_eq_zero.mpr hz)
  refine ⟨A.det.natAbs + 1, ?_⟩
  intro p _ hp
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hz
  have hz' : (A.det : ZMod p) = 0 := (Int.cast_det A).trans hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz'
  have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hd
  rw [Int.natAbs_natCast] at hle
  exact Nat.not_le_of_gt hp hle

end Singmaster.Polarization
