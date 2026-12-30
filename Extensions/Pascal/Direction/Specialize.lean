module

public import Pascal.Direction.Germ
public import Pascal.Direction.Limit
public import Pascal.Direction.Conjugates
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Specialization in the chart at infinity

Every equation of the generic pair in coordinates 1/x and y/x specializes
at a real limit of the directions. Choosing a different embedding for each
conjugate transports the same specialization to the algebraic closure.
-/

@[expose] public section

namespace Singmaster.Directions

open Filter Topology MvPolynomial

variable {A B : ℕ → ℕ} {r : ℝ}

theorem chart_limit (hA : Tendsto A atTop atTop)
    (hr : Tendsto (fun i => (B i : ℝ) / A i) atTop (𝓝 r)) :
    Tendsto (fun i => ![(A i : ℂ)⁻¹, (B i : ℂ) / A i]) atTop (𝓝 ![0,(r : ℂ)]) := by
  refine tendsto_pi_nhds.mpr ?_
  intro i
  fin_cases i
  · have h : Tendsto (fun i => (A i : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hA)
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h
  · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hr

variable {k : Type} [Field k] [Algebra ℚ k] (U : Ultrafilter ℕ)

local notation "K" => Germ (U : Filter ℕ) k
attribute [local instance] germAlgebra

theorem specialize (hU : (U : Filter ℕ) ≤ atTop) (hA : Tendsto A atTop atTop)
    (hr : Tendsto (fun i => (B i : ℝ) / A i) atTop (𝓝 r))
    {z : k} (σ : k →ₐ[ℚ] ℂ) (hσ : σ z = (r : ℂ)) (H : MvPolynomial (Fin 2) k)
    (h : aeval ![((fun i => (A i : k)) : K)⁻¹,
      ((fun i => (B i : k)) : K) / ((fun i => (A i : k)) : K)] H = 0) :
    eval ![0,z] H = 0 := by
  let f := σ.toRingHom
  have h₁ := (zero_germ U (fun i => (A i : k)⁻¹) (fun i => (B i : k) / A i) H).mp h
  have h₂ : ∀ᶠ i in (U : Filter ℕ), eval ![(A i : ℂ)⁻¹,(B i : ℂ) / A i] (H.map f) = 0 := by
    refine h₁.mono fun i hi => ?_
    have hi' := congrArg f hi
    rwa [map_eval_pair, map_zero, map_inv₀, map_div₀, map_natCast, map_natCast] at hi'
  have ht := ((H.map f).continuous_eval.tendsto _).comp (chart_limit hA hr)
  have h₃ : eval ![0,(r : ℂ)] (H.map f) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (ht.mono_left hU) tendsto_const_nhds h₂
  apply f.injective
  rw [map_eval_pair, map_zero, show f z = (r : ℂ) from hσ]
  exact h₃

end Singmaster.Directions
