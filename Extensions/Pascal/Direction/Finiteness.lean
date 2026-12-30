module

public import Pascal.Direction.Specialize
public import Pascal.Direction.Quadratic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A fixed displacement outside the diagonal

The only geometric input is the integral point theorem with three
directions at infinity. The direction equation has a real root of degree
at least three. Three conjugates of this root give the required directions.
-/

@[expose] public section

namespace Singmaster.Directions

open MvPolynomial Filter Topology

/-- The integral point theorem in the chart (1/x, y/x). -/
def ThreeDirections : Prop :=
  ∀ {k K : Type} [Field k] [Algebra ℚ k] [IsAlgClosure ℚ k]
    [Field K] [Algebra k K] {x y : K} {G : MvPolynomial (Fin 2) ℚ} {r : Fin 3 → k},
    Transcendental k x → Irreducible (G.map (algebraMap ℚ k)) →
    aeval ![x,y] (G.map (algebraMap ℚ k)) = 0 → Function.Injective r →
    (∀ i, ∀ H : MvPolynomial (Fin 2) k,
      aeval ![x⁻¹,y/x] H = 0 → eval ![0,r i] H = 0) →
    {p : Fin 2 → ℚ | (∀ i, IsIntegral ℤ (p i)) ∧ eval p G = 0}.Finite

variable {A B : ℕ → ℕ} {r : ℝ}

private theorem unbounded (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hA : Tendsto A atTop atTop) {G : MvPolynomial (Fin 2) ℚ}
    (hp : ∀ᶠ i in (U : Filter ℕ), eval ![(A i : ℚ),(B i : ℚ)] G = 0)
    (hf : {p : Fin 2 → ℚ | (∀ i, IsIntegral ℤ (p i)) ∧ eval p G = 0}.Finite) : False := by
  obtain ⟨C,hC⟩ := (hf.image (fun p => p 0)).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt C
  obtain ⟨i,hi,hn⟩ := (hp.and ((hA.eventually (eventually_ge_atTop N)).filter_mono hU)).exists
  have hle : (A i : ℚ) ≤ C := by
    exact hC ⟨![(A i : ℚ),(B i : ℚ)],⟨by
      intro j
      fin_cases j
      · exact isIntegral_natCast _
      · exact isIntegral_natCast _,hi⟩,rfl⟩
  exact hN.not_ge ((Nat.cast_le.mpr hn).trans hle)

attribute [local instance] germAlgebra

/-- Any limiting slope of such a sequence has degree at most two. -/
theorem degree_at_most_two (h : ThreeDirections)
    (hA : Tendsto A atTop atTop) (hr : Tendsto (fun i => (B i : ℝ) / A i) atTop (𝓝 r))
    {F : MvPolynomial (Fin 2) ℚ} (hne : F ≠ 0)
    (hF : ∀ i, eval ![(A i : ℚ),(B i : ℚ)] F = 0) (ha : IsAlgebraic ℚ r) :
    (minpoly ℚ r).natDegree ≤ 2 := by
  by_contra! hd
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let k := AlgebraicClosure ℚ
  obtain ⟨G,hg,hG⟩ := germ_component (k := k) U A B hne hF
  obtain ⟨z,hz,he⟩ := conjugates (k := k) ha hd
  have ht := germ_transcendental (k := k) U hU hA
  have hf := h ht hg hG hz (by
    intro i H hH
    obtain ⟨σ,hσ⟩ := he i
    exact specialize U hU hA hr σ hσ H hH)
  have hp := (zero_germ U (fun i => (A i : k)) (fun i => (B i : k)) _).mp hG
  exact unbounded (A := A) (B := B) U hU hA
    (hp.mono fun i hi => (eval_nat_pair (k := k) _ _ G).mp hi) hf

theorem unequal_bound (h : ThreeDirections) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) : ∃ M : ℕ, ∀ x y : ℕ, Shift a b x y → x ≤ M := by
  by_contra hinf
  obtain ⟨A,B,r,hs,hA,hr,hl,he⟩ := shift_limit ha hb hinf
  obtain ⟨halg,hd⟩ := direction_degree ha hb hab hl he
  obtain ⟨F,hne,hF⟩ := shift_polynomial ha hb
  exact (Nat.not_succ_le_self 2) (hd.trans
    (degree_at_most_two h hA hr hne (fun i => hF _ _ (hs i)) halg))

end Singmaster.Directions
