module

public import Wide.Polarization.Witt.Homogeneous

/-!
# Differential operators in the two Witt generators
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ τ K : Type} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The base and positive generators extract orders 1 and p of the base increment. -/
def testIndex (p : ℕ) (j : ι × Bool) : ι × Bool →₀ ℕ :=
  Finsupp.single (j.1,false) (weight p j)

omit [Fact p.Prime] in
theorem test_weight {w : ι × Bool → ℕ} (hw : Balanced p w) (j : ι × Bool) :
    Finsupp.weight w (testIndex p j) = w j := by
  rcases j with ⟨i,b⟩
  cases b <;> simp [testIndex, Finsupp.weight_single, weight, hw i]

def gen (p : ℕ) [Fact p.Prime] [CharP K p] (j : ι × Bool) :
    Module.End K (Scalar ι K) := diff p (testIndex p j)

theorem gen_commute :
    (Set.range (gen (ι := ι) (K := K) p)).Pairwise Commute := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  apply LinearMap.ext
  intro F
  exact along_comm (coordinate p) (coordinate p) (testIndex p i) (testIndex p j) F

open scoped IsMulCommutative in
/-- Evaluate polynomials in the commuting invariant differential operators. -/
def op (p : ℕ) [Fact p.Prime] [CharP K p] :
    Scalar ι K →ₐ[K] Module.End K (Scalar ι K) :=
  let U := Algebra.adjoin K (Set.range (gen (ι := ι) (K := K) p))
  letI : IsMulCommutative U := Algebra.isMulCommutative_adjoin K gen_commute
  U.val.comp (aeval (fun j => (⟨gen p j, Algebra.subset_adjoin (Set.mem_range_self j)⟩ : U)))

@[simp] theorem op_X (j : ι × Bool) :
    op p (X j : Scalar ι K) = gen p j := by
  simp [op]

@[simp] theorem op_C (r : K) (F : Scalar ι K) :
    op p (C r) F = r • F := by
  rw [C_eq_algebraMap K _, AlgHom.commutes]
  rfl

@[simp] theorem op_one (F : Scalar ι K) :
    op p 1 F = F := by rw [map_one, one_apply_eq_self]

theorem op_mul (D E F : Scalar ι K) :
    op p (D*E) F = op p D (op p E F) := by rw [map_mul, mul_apply_eq_comp]

theorem op_along (a : ι → W p (Scalar σ K)) (e : σ × Bool →₀ ℕ)
    (D F : Scalar ι K) :
    op p D (along a e F) = along a e (op p D F) := by
  induction D using MvPolynomial.induction_on generalizing F with
  | C => simp
  | add D E hD hE => simp only [map_add, LinearMap.add_apply, hD, hE]
  | mul_X D j hD =>
    simp only [op_mul, op_X, gen, diff]
    rw [along_comm, hD]

theorem op_shift (a : ι → W p K) (D F : Scalar ι K) :
    op p D (shift p a F) = shift p a (op p D F) := by
  induction D using MvPolynomial.induction_on generalizing F with
  | C => simp [smul_eq_C_mul]
  | add D E hD hE => simp only [map_add, LinearMap.add_apply, hD, hE]
  | mul_X D j hD =>
    simp only [op_mul, op_X, gen, diff, along_shift, hD]

/-- Pair a distribution with a polynomial by evaluating its operator at zero. -/
def score (p : ℕ) [Fact p.Prime] [CharP K p] :
    Scalar ι K →ₗ[K] Scalar ι K →ₗ[K] K where
  toFun D :=
    { toFun F := constantCoeff (op p D F)
      map_add' F G := by simp
      map_smul' r F := by simp only [map_smul]; simp [smul_eq_C_mul] }
  map_add' D E := by
    apply LinearMap.ext
    intro F
    simp
  map_smul' r D := by
    apply LinearMap.ext
    intro F
    simp only [map_smul, LinearMap.smul_apply]; simp [smul_eq_C_mul]

theorem score_apply (D F : Scalar ι K) : score p D F = constantCoeff (op p D F) := rfl

@[simp] theorem score_one (F : Scalar ι K) : score p 1 F = constantCoeff F := by
  rw [score_apply, op_one]

theorem score_mul (D E F : Scalar ι K) :
    score p (D*E) F = score p D (op p E F) := by
  rw [score_apply, op_mul, score_apply]

@[simp] theorem score_X (j : ι × Bool) (F : Scalar ι K) :
    score p (X j) F = F.coeff (testIndex p j) := by
  rw [score_apply, op_X]
  exact constantCoeff_diff _ _

theorem coeff_op (D F : Scalar ι K) (e : ι × Bool →₀ ℕ) :
    (op p D F).coeff e = score p D (diff p e F) := by
  rw [score_apply, diff, op_along]
  exact (constantCoeff_diff _ _).symm

end Singmaster.Polarization.Witt

