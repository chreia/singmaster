module

public import Wide.Growing.Evaluation
public import Wide.Growing.Budget
public import Pascal.Decoder.Factors
public import Pascal.Decoder.Mixed

/-!
# The two ordinary row bounds

The excess power of the first falling product stays among the upper
ordinary rows. Its coefficients have Witt weight zero.
-/

@[expose] public section
noncomputable section
namespace Singmaster.Growing

open Products Majority FixedWide MvPolynomial
open Decoder (weighted_X weighted_C)
open Polarization.Witt (weight)

variable {K : Type} [Field K] {a M N k p t c : ℕ}
    {σ : Plan} {F H : Mixed a K}

def excess (σ : Plan) (t : ℕ) := σ.D * time σ t - 2 * joint σ t - divisor σ t

def padded (σ : Plan) (t M : ℕ) (P : MvPolynomial (Fin 4) K) (H : Mixed a K) :=
  map C P * Products.P M (X 0) ^ excess σ t * H

theorem recover (hr : σ.Ready t) (M : ℕ) (P : MvPolynomial (Fin 4) K) (H : Mixed a K) :
    Products.P M (X 0) ^ divisor σ t * padded σ t M P H =
      map C P * (Products.P M (X 0) ^ (σ.D * time σ t - 2 * joint σ t) * H) := by
  have he := Nat.add_sub_of_le (divisor_le hr)
  rw [padded, ← mul_assoc, ← mul_assoc, mul_comm _ (map C P),
    mul_assoc (map C P), ← pow_add, excess, he, mul_assoc]

theorem first_support (hr : σ.Ready t) (hc : 1000*(c+σ.D+1) ≤ σ.C)
    {P : MvPolynomial (Fin 4) K}
    (hp : Weighted (weights4 M N σ.e) (3*(σ.jet t+1)*scale4 M N σ.e) P)
    (hf : Weighted (weights4 M N σ.e)
      (lowCost (time σ t) (joint σ t) c σ.D * scale4 M N σ.e) F) :
    ∀ i ∈ (map C P * F).support, Products.firstRows M N σ.e σ.blocks (σ.power t) σ.D i := by
  let R := weightFiltration (DigitPoly a K) (weights4 M N σ.e)
  have hp' : R.bound (3*(σ.jet t+1)*scale4 M N σ.e) (map C P) :=
    fun i hi => hp i (support_map_subset _ _ hi)
  refine R.mono (R.times hp' hf) (b := firstCut σ.blocks (σ.power t) σ.D (scale4 M N σ.e)) ?_
  rw [← Nat.add_mul, firstCut, Nat.le_div_iff_mul_le (by decide), mul_comm _ 2, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (low_budget hr hc)

theorem second_support (hr : σ.Ready t) (hc : 1000*(c+σ.D+1) ≤ σ.C)
    {P : MvPolynomial (Fin 4) K}
    (hp : Weighted (weights4 M N σ.e) (3*(σ.jet t+1)*scale4 M N σ.e) P)
    (hh : Weighted (weights4 M N σ.e) (c*time σ t * scale4 M N σ.e) H) :
    ∀ i ∈ (padded σ t M P H).support,
      Products.secondRows M N σ.e σ.blocks (σ.power t) σ.C i := by
  let R := weightFiltration (DigitPoly a K) (weights4 M N σ.e)
  have hp' : R.bound (3*(σ.jet t+1)*scale4 M N σ.e) (map C P) :=
    fun i hi => hp i (support_map_subset _ _ hi)
  have hx := R.falling (weighted_X _ _ 0) M
  rw [mul_comm M, weights4_first] at hx
  refine R.mono (R.times (R.times hp' (R.power hx (excess σ t))) hh)
    (b := (σ.C+2)*(σ.blocks*σ.power t)*scale4 M N σ.e) ?_
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (high_budget hr hc)

theorem constant_coefficients (p : ℕ) (P : MvPolynomial (Fin 4) K)
    (h : ∀ i, Weighted (weight p) (c*t*p) (H.coeff i)) :
    ∀ i, Weighted (weight p) (c*t*p) ((map C P * H).coeff i) := by
  let R := (weightFiltration K (weight p : Inputs a × Bool → ℕ)).coefficients (Fin 4)
  have hp : R.bound 0 (map C P) := by
    intro i
    rw [coeff_map]
    exact weighted_C _ _
  have hw := R.times hp (show R.bound (c*t*p) H from h)
  rw [Nat.zero_add] at hw
  exact hw

theorem padded_witt (σ : Plan) (t M p : ℕ) (P : MvPolynomial (Fin 4) K)
    (h : ∀ i, Weighted (weight p) (bracket σ t c*p) (H.coeff i)) :
    ∀ i, Weighted (weight p) (bracket σ t c*p) ((padded σ t M P H).coeff i) := by
  have he := constant_coefficients (c := c) (t := time σ t) p
    (P * Products.P M (X 0) ^ excess σ t) h
  rw [map_mul, map_pow, Products.map_P, map_X] at he
  exact he

end Singmaster.Growing
