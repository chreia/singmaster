module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Sampling ordinary monomials

For a finite list of distinct monomials over an infinite field there are
as many evaluation points whose evaluation vectors form a basis. Both
coefficient recovery and diagonal extraction use this same basis.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Module MvPolynomial

variable {K θ ι : Type*} [Field K] [Fintype ι]

def moment (z : θ → K) (r : θ →₀ ℕ) : K := eval z (monomial r 1)

structure Samples (K : Type*) [Field K] (e : ι → θ →₀ ℕ) where
  point : ι → θ → K
  basis : Basis ι K (ι → K)
  entry : ∀ i j, basis i j = moment (point i) (e j)

theorem expand_linear (f : (ι → K) →ₗ[K] K) (v : ι → K) :
    f v = ∑ i, v i * f (Pi.basisFun K ι i) := by
  have hh := congrArg f ((Pi.basisFun K ι).sum_repr v).symm
  simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] using hh

theorem moment_span [Infinite K] {e : ι → θ →₀ ℕ} (he : Function.Injective e) :
    Submodule.span K (Set.range (fun z : θ → K => fun i => moment z (e i))) = ⊤ := by
  classical
  by_contra h
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let c (i : ι) := f (Pi.basisFun K ι i)
  have hp : (∑ i, monomial (e i) (c i)) = 0 := by
    apply MvPolynomial.funext
    intro z
    have h₀ : f (fun i => moment z (e i)) = 0 := by
      apply LinearMap.mem_ker.mp
      exact hker (Submodule.subset_span ⟨z,rfl⟩)
    rw [expand_linear] at h₀
    simpa only [map_sum, map_zero, eval_monomial, c, moment, one_mul, mul_comm] using h₀
  apply hf
  apply (Pi.basisFun K ι).ext
  intro i
  have hi := congrArg (fun p : MvPolynomial θ K => p.coeff (e i)) hp
  simpa only [coeff_sum, coeff_monomial, he.eq_iff, Fintype.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, c,
    LinearMap.zero_apply] using hi

theorem samples_exist (K : Type*) [Field K] [Infinite K] {e : ι → θ →₀ ℕ}
    (he : Function.Injective e) : Nonempty (Samples K e) := by
  let hs := (moment_span (K := K) he).ge
  let b := Basis.ofSpan hs
  let c := b.reindex (b.indexEquiv (Pi.basisFun K ι))
  have h (i : ι) : ∃ z, (fun j => moment z (e j)) = c i := by
    apply Basis.ofSpan_subset hs
    rw [show c i = b ((b.indexEquiv (Pi.basisFun K ι)).symm i) by
      exact Basis.reindex_apply _ _ _]
    exact ⟨_,rfl⟩
  choose z hz using h
  exact ⟨⟨z,c,fun i j => congrFun (hz i).symm j⟩⟩

namespace Samples

variable {e : ι → θ →₀ ℕ} (S : Samples K e)

def weight (i j : ι) : K := S.basis.coord i (Pi.basisFun K ι j)

theorem recover (v : ι → K) (j : ι) :
    ∑ i, S.basis.coord i v * moment (S.point i) (e j) = v j := by
  have h := congrFun (S.basis.sum_repr v) j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S.entry,
    Basis.coord_apply] using h

theorem diagonal [DecidableEq ι] (i j : ι) :
    ∑ k, S.weight i k * moment (S.point j) (e k) = if j = i then 1 else 0 := by
  have h := expand_linear (S.basis.coord i) (S.basis j)
  rw [Basis.coord_apply, Basis.repr_self_apply] at h
  simpa only [weight, S.entry, mul_comm] using h.symm

end Samples

end Singmaster.Rectangle

