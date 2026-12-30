module

public import Wide.Polarization.Witt.Represent

/-!
# The primitive tests for the two linear coefficients
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ K : Type} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem test_ne_zero (i : ι × Bool) : testIndex p i ≠ 0 := by
  intro h
  apply weight_ne_zero (p := p) i
  rw [← test_weight (balanced_weight p), h, map_zero]

theorem test_injective : Function.Injective (testIndex (ι := ι) p) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hc := congrArg (Finsupp.weight (weight p)) h
  rw [test_weight (balanced_weight p), test_weight (balanced_weight p)] at hc
  have hij : i = j := by
    by_contra hn
    apply weight_ne_zero (p := p) (i,b)
    have hs := DFunLike.congr_fun h (i,false)
    rw [testIndex, testIndex, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (i,false) ≠ (j,false) by simp [hn])] at hs
    exact hs
  subst j
  have hn := (Fact.out : p.Prime).ne_one
  cases b <;> cases c <;> simp_all [weight]

theorem gen_C (j : ι × Bool) (r : K) : gen p j (C r) = 0 := by
  rw [gen, diff, along_apply, series_C]
  exact coeff_C_of_ne_zero (test_ne_zero _) _

@[simp] theorem score_C (D : Scalar ι K) (r : K) :
    score p D (C r) = D.coeff 0 * r := by
  induction D using MvPolynomial.induction_on with
  | C a => simp [score_apply, smul_eq_C_mul]
  | add D E hD hE => simp [hD, hE, add_mul]
  | mul_X D j =>
    rw [score_mul, op_X, gen_C, map_zero]
    simp [← constantCoeff_eq]

def probe (p : ℕ) (j : ι × Bool) : Scalar ι K :=
  X (j.1,false) ^ weight p j

theorem probe_monomial (p : ℕ) (j : ι × Bool) :
    probe (K := K) p j = monomial (testIndex p j) 1 := X_pow_eq_monomial

theorem probe_series (j : ι × Bool) :
    series (coordinate p) (probe (K := K) p j) = C (probe p j) + probe p j := by
  have hh : series (coordinate p) (X (j.1,false) : Scalar ι K) =
      C (X (j.1,false)) + X (j.1,false) := by
    simp [series]
  unfold probe
  rw [map_pow, hh, map_pow]
  cases j with
  | mk i b => cases b <;> simp [weight, add_pow_char]

theorem gen_probe [DecidableEq ι] (i j : ι × Bool) :
    gen p j (probe (K := K) p i) = C (if i = j then 1 else 0) := by
  rw [gen, diff, along_apply, probe_series, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_C_of_ne_zero (test_ne_zero _), zero_add, probe_monomial, coeff_monomial]
  simp [test_injective.eq_iff, apply_ite C]

theorem score_probe (D : Scalar ι K) (i : ι × Bool) :
    score p D (probe p i) = D.coeff (Finsupp.single i 1) := by
  classical
  induction D using MvPolynomial.induction_on with
  | C a =>
    rw [score_apply, op_C, smul_eq_C_mul, map_mul,
      coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero)]
    simp [probe, weight_ne_zero]
  | add D E hD hE => simp [hD, hE]
  | mul_X D j =>
    rw [score_mul, op_X, gen_probe, score_C, coeff_mul_X']
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]

theorem restrict_base [Fintype ι] (A : σ → ι → ℤ) (b : σ) :
    restrictAt (code (K := K) A p) (X (b,false)) =
      ∑ i, C (A b i : K) * X (i,false) := by
  change W.base (W.map (restrictAt (code A p)) (coordinate p b)) = _
  rw [restrictAt_coordinate]
  simp only [code, signed, map_sum, map_mul, map_intCast]
  simp [W.base]

theorem restrict_probe [Fintype ι] (A : σ → ι → ℤ) (b : σ) (t : Bool) :
    restrictAt (code A p) (probe (K := ZMod p) p (b,t)) =
      ∑ i, C (A b i : ZMod p) * probe p (i,t) := by
  cases t
  · simpa [probe, weight] using restrict_base (p := p) (K := ZMod p) A b
  · simp only [probe, weight, ↓reduceIte, map_pow, restrict_base, sum_pow_char, mul_pow]
    simp only [← map_pow, field_pth]

theorem Represents.linear [Fintype ι] {A : σ → ι → ℤ} {i : ι} {t : Bool}
    {V : Scalar σ (ZMod p)} (h : Represents A p (i,t) V) (b : σ) :
    V.coeff (Finsupp.single (b,t) 1) = (A b i : ZMod p) := by
  classical
  rw [← score_probe (p := p), h.eval, restrict_probe, coeff_sum]
  simp only [coeff_C_mul, probe_monomial, coeff_monomial, test_injective.eq_iff,
    Prod.mk.injEq, and_true]
  simp

end Singmaster.Polarization.Witt

