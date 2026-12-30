module

public import Wide.Polarization.Linear.API
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.ZMod

/-!
# Making the prescribed independent forms into coordinates

Adjoin a variable for each form. Correct the original variables by linear
combinations of the differences between the new variables and the forms.
Substituting the forms back cancels every correction.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear.Split

open MvPolynomial

variable {σ ι K : Type} [Fintype σ] [Fintype ι] [Field K]

def Dual (A : σ → ι → ℤ) (B : σ → ι → K) : Prop :=
  ∀ i j, ∑ b, (A b i : K) * B b j = (Finsupp.single i 1 : ι →₀ K) j

omit [Fintype ι] in
theorem dual_exists (A : σ → ι → ℤ)
    (hind : LinearIndependent K (fun i b => (A b i : K))) : ∃ B : σ → ι → K, Dual A B := by
  classical
  obtain ⟨g, hg⟩ := hind.repr.exists_extend
  refine ⟨fun b j => g (Pi.single b 1) j, ?_⟩
  intro i j
  let v : σ → K := fun b => (A b i : K)
  have he : g v = Finsupp.single i 1 := by
    let x : Submodule.span K (Set.range (fun i b => (A b i : K))) :=
      ⟨v, Submodule.subset_span ⟨i, rfl⟩⟩
    exact (LinearMap.congr_fun hg x).trans (hind.repr_eq_single i x rfl)
  have hv : ∑ b, v b • (Pi.single b 1 : σ → K) = v := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  let gj : (σ → K) →ₗ[K] K := (Finsupp.lapply j).comp g
  calc
    ∑ b, (A b i : K) * g (Pi.single b 1) j =
        gj (∑ b, v b • (Pi.single b 1 : σ → K)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [map_smul]
      rfl
    _ = _ := by
      rw [hv]
      exact congrArg (fun w : ι →₀ K => w j) he

variable (K) (A : σ → ι → ℤ)

/-- Recover the original variables and forms from the enlarged set of variables. -/
def down : σ ⊕ ι → MvPolynomial σ K := Sum.elim X (form K A)

/-- The forms in the enlarged polynomial ring, using only its first family. -/
def leftForm (i : ι) : MvPolynomial (σ ⊕ ι) K :=
  ∑ b, C (A b i : K) * X (Sum.inl b)

/-- The remainders use only the second family of variables. -/
def right : σ ⊕ ι → MvPolynomial ι K := Sum.elim (fun _ => 0) X

variable {K} (B : σ → ι → K)

def up (b : σ) : MvPolynomial (σ ⊕ ι) K :=
  X (Sum.inl b) + ∑ i, C (B b i) * (X (Sum.inr i) - leftForm K A i)

omit [Fintype ι] in
theorem down_homogeneous (j : σ ⊕ ι) : (down K A j).IsHomogeneous 1 := by
  cases j with
  | inl b => exact isHomogeneous_X _ _
  | inr i => exact IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

omit [Fintype σ] [Fintype ι] in
theorem right_homogeneous (j : σ ⊕ ι) : (right K j).IsHomogeneous 1 := by
  cases j with
  | inl b => exact isHomogeneous_zero _ _ _
  | inr i => exact isHomogeneous_X _ _

theorem up_homogeneous (b : σ) : (up A B b).IsHomogeneous 1 := by
  apply IsHomogeneous.add (isHomogeneous_X _ _)
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.sub (isHomogeneous_X _ _)
  exact IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem down_up (b : σ) : aeval (down K A) (up A B b) = X b := by
  simp [up, down, leftForm, form]

theorem up_form (hB : Dual A B) (i : ι) :
    aeval (up A B) (form K A i) = X (Sum.inr i) := by
  classical
  let D (j : ι) : MvPolynomial (σ ⊕ ι) K := X (Sum.inr j) - leftForm K A j
  have hsum : (∑ b, ∑ j, C (A b i : K) * (C (B b j) * D j)) = D i := by
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, hB i]
    simp [Finsupp.single_apply]
  simp only [form, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, up, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib]
  change leftForm K A i + (∑ b, ∑ j, C (A b i : K) * (C (B b j) * D j)) = _
  rw [hsum, show D i = _ from rfl, add_sub_cancel]

end Singmaster.Polarization.Linear.Split
