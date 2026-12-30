import Interior
import Pascal.FibAsymptotic.Main
import Pascal.Frequencies.Main
import Schedule.Single

/-!
# Explicit uniform boundedness and occurrence frequencies
-/

namespace Singmaster

theorem single_bound (t : ℕ) :
    (solutions t).Finite ∧ (solutions t).ncard ≤ 2^(10^250 : ℕ) :=
  ⟨solutions_finite t,(Numerals.bound_all t).trans_eq Numerals.bound_eq⟩

open Filter Real FibFamily Asymptotics
open scoped goldenRatio Topology

theorem five_count :
    ∃ D : ℕ, ∀ X : ℕ,
      Frequencies.atLeast 5 X ≤ (Nat.log2 X - 1) * (Nat.log2 X)^D := by
  obtain ⟨D,hD⟩ := Frequencies.global_counts full_sparse
  exact ⟨D,fun X => (hD X).1⟩

theorem four_expansion {r : ℕ} (hr : 0 < r) :
    (fun X : ℕ => (Frequencies.exactly 4 X:ℝ) - Frequencies.series X r) =o[atTop]
      fun X => (X:ℝ)^(1/(r:ℝ)) :=
  Frequencies.four_expansion full_sparse hr

theorem four_remainder {r : ℕ} (hr : 1 ≤ r) :
    (fun X : ℕ => (Frequencies.exactly 4 X:ℝ) - Frequencies.series X r) =O[atTop]
      fun X => (X:ℝ)^(1/((r+1:ℕ):ℝ)) :=
  Frequencies.four_remainder full_sparse hr

theorem four_next_limit {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun X : ℕ =>
      ((Frequencies.exactly 4 X:ℝ) - Frequencies.series X r) / (X:ℝ)^(1/((r+1:ℕ):ℝ)))
      atTop (𝓝 (((r+1).factorial:ℝ)^(1/((r+1:ℕ):ℝ)))) :=
  Frequencies.four_next_limit full_sparse hr

theorem four_sqrt :
    Tendsto (fun X : ℕ => (Frequencies.exactly 4 X:ℝ) / Real.sqrt X)
      atTop (𝓝 (Real.sqrt 2)) :=
  Frequencies.four_sqrt full_sparse

theorem eight_count_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ({t : ℕ | t ≤ X ∧ (solutions t).ncard = 8}.ncard : ℝ) <
      (1 / (4 * log φ) + ε) * log (log X) :=
  Classification.eight_count_upper Directions.interior_rigidity full_sparse hε

theorem eight_spacing :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v →
      (solutions u).ncard = 8 → (solutions v).ncard = 8 → (u:ℝ)^(φ^4) < v :=
  Classification.eight_spacing_endpoint Directions.interior_rigidity full_sparse

theorem eight_density_iff (δ : ℝ) :
    Tendsto (fun B : ℕ => ({i : ℕ | 0 < i ∧ i ≤ B ∧ Classification.Extra i}.ncard : ℝ) / B)
      atTop (𝓝 δ) ↔
    Tendsto (fun X : ℕ => ({t : ℕ | t ≤ X ∧ (solutions t).ncard = 8}.ncard : ℝ) /
      log (log X)) atTop (𝓝 (δ / (4 * log φ))) :=
  Classification.eight_density_iff Directions.interior_rigidity full_sparse δ

theorem eight_spacing_refined {a : ℝ} (ha : a < spacingFactor) :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v →
      (solutions u).ncard = 8 → (solutions v).ncard = 8 →
      a * ((u:ℝ)^(φ^4) * (log u)^logExponent) < v :=
  Classification.eight_spacing_refined Directions.interior_rigidity full_sparse ha

end Singmaster

#print axioms Singmaster.single_bound
#print axioms Singmaster.five_count
#print axioms Singmaster.four_expansion
#print axioms Singmaster.four_remainder
#print axioms Singmaster.four_next_limit
#print axioms Singmaster.four_sqrt
#print axioms Singmaster.six_count_lower
#print axioms Singmaster.six_count_location
#print axioms Singmaster.FibFamily.index_asymptotic
#print axioms Singmaster.FibFamily.value_asymptotic
#print axioms Singmaster.FibFamily.log_gap_limit
#print axioms Singmaster.FibFamily.value_spacing_iff
#print axioms Singmaster.eight_count_upper
#print axioms Singmaster.eight_spacing
#print axioms Singmaster.eight_density_iff
#print axioms Singmaster.FibFamily.spacing_ratio
#print axioms Singmaster.FibFamily.spacingFactor_gt_one
#print axioms Singmaster.eight_spacing_refined
