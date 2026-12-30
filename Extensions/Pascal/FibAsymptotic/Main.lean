module

public import Pascal.FibAsymptotic.Density
public import Pascal.FibAsymptotic.Refined
public import Pascal.Classification.Main

/-!
# Frequency and spacing of eightfold entries under the classification hypotheses
-/

@[expose] public section

namespace Singmaster.Classification

open Filter Real FibFamily Directions
open scoped goldenRatio Topology

variable (hr : InteriorRigidity) (hs : Affine.FullSparse)
include hr hs

theorem eight_eventually_occurs :
    ∀ᶠ t in atTop, (countedPairs t).ncard = 8 → Occurs t := by
  obtain ⟨T,hT⟩ := eventual_exceptional hr hs
  exact (eventually_ge_atTop T).mono fun t ht he => ((hT t ht).2.mp he).occurs

theorem eight_count_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ({t : ℕ | t ≤ X ∧ (countedPairs t).ncard = 8}.ncard : ℝ) <
      (1 / (4 * log φ) + ε) * log (log X) :=
  count_upper_of_eventual_subset (eight_eventually_occurs hr hs) hε

/-- The precise frequency of eightfold entries is equivalent to a density
statement for the indices with an additional column. -/
theorem eight_density_iff (δ : ℝ) :
    Tendsto (fun B : ℕ => ({i : ℕ | 0 < i ∧ i ≤ B ∧ Extra i}.ncard : ℝ) / B)
      atTop (𝓝 δ) ↔
    Tendsto (fun X : ℕ => ({t : ℕ | t ≤ X ∧ (countedPairs t).ncard = 8}.ncard : ℝ) /
      log (log X)) atTop (𝓝 (δ / (4 * log φ))) := by
  obtain ⟨T,hT⟩ := eventual_exceptional hr hs
  exact density_iff ((eventually_ge_atTop T).mono fun t ht => (hT t ht).2) δ

theorem eight_spacing {β : ℝ} (hb : β < φ^4) :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v →
      (countedPairs u).ncard = 8 → (countedPairs v).ncard = 8 → (u:ℝ)^β < v :=
  spacing_of_eventual_subset (eight_eventually_occurs hr hs) hb

/-- The same gap holds at the exact exponent `φ^4 = (7 + 3√5) / 2`. -/
theorem eight_spacing_endpoint :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v →
      (countedPairs u).ncard = 8 → (countedPairs v).ncard = 8 → (u:ℝ)^(φ^4) < v :=
  subset_spacing (eight_eventually_occurs hr hs) value_spacing_endpoint

/-- A further power of the logarithm separates eightfold entries.
The choice `a = 1` is valid by `spacingFactor_gt_one`. -/
theorem eight_spacing_refined {a : ℝ} (ha : a < spacingFactor) :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v →
      (countedPairs u).ncard = 8 → (countedPairs v).ncard = 8 →
      a * ((u:ℝ)^(φ^4) * (log u)^logExponent) < v :=
  subset_gap (f := fun u => a * ((u:ℝ)^(φ^4) * (log u)^logExponent))
    (eight_eventually_occurs hr hs) (eventual_refined_spacing ha)

end Singmaster.Classification
