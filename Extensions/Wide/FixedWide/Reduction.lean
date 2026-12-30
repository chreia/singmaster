module

public import Wide.FixedWide.Statement

/-!
# Reduction of four base exponents

Only the four ordinary inputs have a diagonal relation. All digit slots
and upper Witt slots remain unchanged. Consequently the remainder cost
is at most 4p independent of the number of digits.
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Contact Decoder Majority Polarization.Witt MvPolynomial
open Products (P weights4 scale4)

variable {a p M N L : ℕ}

def ordinaryGrade (a M N L : ℕ) : Inputs a × Bool → ℕ
  | (.inr j, false) => weights4 M N L j
  | _ => 0

def activeGrade (a p : ℕ) : Inputs a × Bool → ℕ
  | (.inr _, false) => 0
  | (_, true) => p
  | (_, false) => 1

def residue (a p : ℕ) : Inputs a × Bool → ℕ
  | (.inr _, false) => p
  | _ => 0

theorem residue_total (a p : ℕ) : ∑ s, residue a p s = 4*p := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [residue]

variable (K : Type) [CommRing K]

def ideal (p a : ℕ) : Ideal (Mixed a K) :=
  Ideal.span (Set.range fun i : Fin 4 => (C (X (.inr i,false))) ^ p - X i)

abbrev codedChart (p a M N L : ℕ) : Chart (Mixed a K) where
  ord := weightFiltration (DigitPoly a K) (weights4 M N L)
  wit := (weightFiltration K (weight p)).coefficients (Fin 4)
  I := ideal K p a
  p := p
  q := P M (X 0)

theorem codedBase (p a M N L : ℕ) (j : Fin 4) :
    Base (codedChart K p a M N L) (weights4 M N L j) (C (X (.inr j,false))) (X j) :=
  by
    refine ⟨Ideal.subset_span ⟨j,rfl⟩, weighted_C _ _, ?_, weighted_X _ _ _, ?_⟩
    · have h : Weighted (weight p) 1 (X (.inr j,false) : DigitPoly a K) := by
        simpa [weight] using weighted_X K (weight p : Inputs a × Bool → ℕ) (.inr j,false)
      exact Filtration.coefficients_C (weightFiltration K (weight p)) h
    · exact Filtration.coefficients_X (weightFiltration K (weight p)) _

theorem variableExpand (hp : 0 < p) (M N L : ℕ) (s : Inputs a × Bool) (e : ℕ) :
    Expand (codedChart K p a M N L) (e / p * ordinaryGrade a M N L s)
      (activeGrade a p s * e + residue a p s) 0 (C (X s ^ e)) := by
  rw [map_pow]
  have h (s : Inputs a × Bool) :
      Expand (codedChart K p a M N L) (e*0) (e*weight p s) (e*0) ((C (X s)) ^ e) := by
    apply Expand.power
    exact Expand.of_bounds (weighted_C _ _)
      (Filtration.coefficients_C (weightFiltration K (weight p)) (weighted_X _ _ _))
  rcases s with ⟨j|j,b⟩
  · cases b
    · simpa [ordinaryGrade, activeGrade, residue, weight] using h (.inl j,false)
    · simpa [ordinaryGrade, activeGrade, residue, weight, Nat.mul_comm] using h (.inl j,true)
  cases b
  · refine ((codedBase K p a M N L j).power e).mono le_rfl ?_ le_rfl
    exact (Nat.mod_lt _ hp).le.trans (Nat.le_add_left _ _)
  · simpa [ordinaryGrade, activeGrade, residue, weight, Nat.mul_comm] using h (.inr j,true)

variable {K} {d w : ℕ}

theorem reduce_bounds (hp : 0 < p) {F : DigitPoly a K}
    (ho : Weighted (ordinaryGrade a M N L) (d*p) F)
    (hw : Weighted (activeGrade a p) w F) :
    Expand (codedChart K p a M N L) d (w + 4*p) 0 (C F) := by
  rw [← support_sum_monomial_coeff F, map_sum]
  apply Expand.sum
  intro e he
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by intro; exact pow_zero _), map_mul, map_prod]
  have h₁ := ho e he
  have h₂ := hw e he
  rw [Finsupp.sum_fintype _ _ (by simp)] at h₁ h₂
  have hc : Expand (codedChart K p a M N L) 0 0 0 (C (C (F.coeff e))) :=
    Expand.of_bounds (weighted_C _ _)
      (Filtration.coefficients_C (weightFiltration K (weight p)) (weighted_C _ _))
  refine (hc.times (Expand.prod (S := Finset.univ)
    (fun s _ => variableExpand K hp M N L s (e s)))).mono ?_ ?_ le_rfl
  · rw [zero_add]
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun s _ => ?_) h₁
    rw [Nat.mul_right_comm, Nat.mul_comm _ (ordinaryGrade _ _ _ _ _)]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  · rw [zero_add, Finset.sum_add_distrib, residue_total]
    exact Nat.add_le_add_right h₂ _

end Singmaster.FixedWide
