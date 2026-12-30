module

public import Pascal.Cubic.Perturb
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Finset

abbrev Idx := Fin 8
abbrev Vec := Idx → ℝ
abbrev Mat := Matrix Idx Idx ℝ

def shift (d : ℕ) : Mat := .of fun i j => if i.val = j.val + d then (1/4096:ℝ)^d else 0

@[simp] theorem shift_zero : shift 0 = 1 := by
  ext i j
  simp [shift, Matrix.one_apply, Fin.ext_iff]

theorem shift_mul (m n : ℕ) : shift m * shift n = shift (m+n) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : j.val + n < 8
  · rw [sum_eq_single (⟨j.val+n,h⟩ : Idx)]
    · simp [shift, pow_add, show j.val+n+m = j.val+(m+n) by omega]
    · intro k _ hne
      simp [shift, show k.val ≠ j.val+n by exact fun e => hne (Fin.ext e)]
    · simp
  · rw [sum_eq_zero]
    · simp [shift, show i.val ≠ j.val+(m+n) by omega]
    · intro k _
      simp [shift, show k.val ≠ j.val+n by omega]

@[simp] theorem shift_pow (m : ℕ) : shift 1 ^ m = shift m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, shift_mul]

theorem shift_large {m : ℕ} (hm : 8 ≤ m) : shift m = 0 := by
  ext i j
  simp [shift, show i.val ≠ j.val+m by omega]

def newton (z : Vec) : Mat := .of fun i j => ∏ k ∈ Iio j, 4096 * (z i - z k)

theorem newton_tri (z : Vec) : (newton z).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  rw [newton, of_apply]
  exact prod_eq_zero (mem_Iio.mpr hij) (by simp)

theorem newton_unit {z : Vec} (hz : Function.Injective z) : IsUnit (newton z).det := by
  rw [det_of_isLowerTriangular _ (newton_tri _), isUnit_iff_ne_zero]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [newton, of_apply, prod_ne_zero_iff]
  intro j hj
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hz.ne (mem_Iio.mp hj).ne'))

theorem newton_bound {z : Vec} {ε : ℝ} (hz : ∀ i, |z i| ≤ ε) :
    |(newton z).det| ≤ (8192*ε)^28 := by
  rw [det_of_isLowerTriangular _ (newton_tri _), Finset.abs_prod]
  have hs : (∑ j : Idx, j.val) = 28 := by simp [Idx, Fin.sum_univ_succ]
  rw [← hs, ← Finset.prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro i _
  rw [newton, of_apply, ← Fin.card_Iio i]
  refine product_bound _ (fun j => ?_) _
  rw [abs_mul, abs_of_pos (show (0:ℝ)<4096 by norm_num)]
  linarith [abs_sub (z i) (z j), hz i, hz j]

theorem newton_step (z : Vec) :
    diagonal z * newton z = newton z * (diagonal z + shift 1) := by
  ext i j
  rw [diagonal_mul, mul_add, Matrix.add_apply, mul_diagonal, Matrix.mul_apply]
  by_cases h : j.val+1 < 8
  · let j' : Idx := ⟨j.val+1,h⟩
    have hj : Iio j' = insert j (Iio j) := by
      ext k
      simp [j', Fin.lt_def]
    rw [sum_eq_single j']
    · simp only [newton, of_apply, shift, hj, prod_insert (show j ∉ Iio j by simp),
        show j'.val = j.val + 1 by rfl, ite_true]
      ring
    · intro k _ hne
      simp [shift, show k.val ≠ j.val+1 by exact fun e => hne (Fin.ext e)]
    · simp
  · rw [sum_eq_zero]
    · by_cases he : i=j
      · subst j
        ring
      · have hv : i.val ≠ j.val := fun eq => he (Fin.ext eq)
        rw [newton_tri z (i:=i) (j:=j) (show i.val < j.val by omega)]
        ring
    · intro k _
      simp [shift, show k.val ≠ j.val+1 by omega]

def lift (z : Vec) (hz : Function.Injective z) : Vec →ₐ[ℝ] Mat where
  toFun u := (newton z)⁻¹ * diagonal u * newton z
  map_zero' := by simp
  map_one' := by simp [nonsing_inv_mul _ (newton_unit hz)]
  map_add' u v := by
    rw [show diagonal (u+v) = diagonal u + diagonal v from map_add (diagonalAlgHom ℝ) u v,
        mul_add, add_mul]
  map_mul' u v := by
    rw [show diagonal (u*v) = diagonal u * diagonal v from map_mul (diagonalAlgHom ℝ) u v]
    simp only [mul_assoc]
    rw [← mul_assoc (newton z) (newton z)⁻¹, mul_nonsing_inv _ (newton_unit hz), one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp [diagonal_smul, nonsing_inv_mul _ (newton_unit hz)]

theorem lift_z {z : Vec} (hz : Function.Injective z) :
    lift z hz z = diagonal z + shift 1 := by
  change (newton z)⁻¹ * diagonal z * newton z = _
  rw [mul_assoc, newton_step, ← mul_assoc, nonsing_inv_mul _ (newton_unit hz), one_mul]

def evalM (f : Idx → Vec) : Mat := Matrix.of fun i j => f j i

def diffM (z : Vec) (hz : Function.Injective z) (f : Idx → Vec) : Mat :=
  .of fun i j => lift z hz (f j) i 0


theorem samples_mul (A : Mat) (B : Idx → Mat) (f : Idx → Vec)
    (h : ∀ j, diagonal (f j) * A = A * B j) (h0 : ∀ i, A i 0 = 1) :
    evalM f = A * Matrix.of (fun i j => B j i 0) := by
  ext i j
  have hv := congrArg (fun D : Mat => D i 0) (h j)
  change (diagonal (f j) * A) i 0 = _ at hv
  rw [diagonal_mul, h0 i, mul_one] at hv
  exact hv

theorem samples_eq (A : Mat) (h : IsUnit A.det) (u : Vec) :
    diagonal u * A = A * (A⁻¹ * diagonal u * A) := by
  rw [← mul_assoc, ← mul_assoc, mul_nonsing_inv _ h, one_mul]

theorem lift_samples {z : Vec} (hz : Function.Injective z) (f : Idx → Vec) :
    evalM f = newton z * diffM z hz f := by
  refine samples_mul (newton z) (fun j => lift z hz (f j)) f ?_ ?_
  · exact fun j => samples_eq _ (newton_unit hz) (f j)
  · intro i
    simp [newton, show Iio (0 : Idx) = ∅ by decide]

end Singmaster.Cubic
