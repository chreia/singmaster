module

public import Wide.Polarization.Linear.Graded
public import Mathlib.Algebra.Field.ZMod

/-!
# From the monomial box to polynomials

Restriction of coefficients intertwines multiplication by each form with
the corresponding raising operator. The resulting projection certifies
independence of the columns as soon as it intertwines in degree zero.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open Finset MvPolynomial
open scoped Classical

variable {ι σ : Type} {K : Type} [Field K] {q : ℕ}

/-- Coefficient restriction to the truncated algebra. -/
def sample (q : ℕ) (K : Type) [Field K] :
    MvPolynomial σ K →ₗ[K] Vec σ q K := LinearMap.pi fun d => lcoeff K d.val

@[simp] theorem sample_apply (F : MvPolynomial σ K) (d : Box σ q) :
    sample q K F d = F.coeff d.val := rfl

theorem sample_monomial (d : σ →₀ ℕ) (c : K) :
    sample q K (monomial d c) = c • col q K d := by
  funext e
  by_cases he : e.val = d
  · simp [he]
  · simp [he,Ne.symm he]

theorem sample_one : sample q K (1 : MvPolynomial σ K) = col q K 0 := by
  simpa using sample_monomial (σ := σ) (q := q) 0 (1 : K)

theorem sample_homogeneous {F : MvPolynomial σ K} {n : ℕ} (hF : F.IsHomogeneous n) :
    cut q K n (sample q K F) = sample q K F := by
  funext d
  by_cases hd : d.val.degree = n
  · simp [hd]
  · simp [hd,hF.coeff_eq_zero hd]

variable [Fintype σ]

theorem sample_X (b : σ) (F : MvPolynomial σ K) :
    sample q K (X b * F) = raise q K b (sample q K F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [mul_comm, ← pow_one (X b : MvPolynomial σ K), ← monomial_add_single,
      sample_monomial, sample_monomial, map_smul, raise_col]
  | add F G hf hg => rw [mul_add, map_add, hf,hg,map_add,map_add]

theorem sample_form (A : σ → ι → ℤ) (i : ι) (F : MvPolynomial σ K) :
    sample q K (form K A i * F) = inc q K A i (sample q K F) := by
  simp only [form, sum_mul, smul_mul_assoc, ← smul_eq_C_mul, map_sum, map_smul, sample_X, inc_apply]

variable {A : σ → ι → ℤ} {D p : ℕ} [Fact p.Prime]

theorem Graded.project {L : Vec σ q (ZMod p) →ₗ[ZMod p] MvPolynomial ι (ZMod p)}
    (h : Graded A D L) : Project A D q p (L.comp (sample q (ZMod p))) := by
  constructor
  · rw [LinearMap.comp_apply, sample_one, h.one]
  · intro n F hf
    have he := h.homogeneous n (sample q (ZMod p) F)
    rw [sample_homogeneous hf] at he
    exact he
  · rintro d ⟨b,hb⟩
    rw [LinearMap.comp_apply, sample_monomial, one_smul, col_out (fun h => hb.not_gt (h b)),
      map_zero]
  · intro i n F hF hn
    rw [LinearMap.comp_apply, sample_form, LinearMap.comp_apply]
    simpa only [sample_homogeneous hF] using h.mul i n hn (sample q (ZMod p) F)

variable [Fintype ι]

theorem exists_project (hq : 0 < q)
    (hinj : ∀ n < D, Function.Injective (stable q (ZMod p) A n)) :
    ∃ L, Project A D q p L := by
  obtain ⟨L,hL⟩ := exists_graded hq hinj
  exact ⟨_,hL.project⟩

theorem Project.independent {L : MvPolynomial σ (ZMod p) →ₗ[ZMod p] MvPolynomial ι (ZMod p)}
    (h : Project A D q p L) (hd : 0 < D) :
    LinearIndependent (ZMod p) (fun i b => (A b i : ZMod p)) := by
  have he (i : ι) : L (form (ZMod p) A i) = X i := by
    simpa [h.one] using h.mul i (isHomogeneous_one _ _) hd
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hz (b : σ) : ∑ j, c j * (A b j : ZMod p) = 0 := by
    simpa [Finset.sum_apply] using congrFun hc b
  have hs : ∑ j, c j • form (ZMod p) A j = 0 := by
    simp only [form, ← smul_eq_C_mul, Finset.smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul,hz]
  have hx := congrArg L hs
  simp only [map_sum, map_smul, he, map_zero] at hx
  let v (j : ι) : ZMod p := if j = i then 1 else 0
  simpa [v] using congrArg (aeval v) hx

end Singmaster.Polarization.Linear
