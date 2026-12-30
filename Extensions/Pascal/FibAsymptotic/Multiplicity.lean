module

public import Pascal.FibAsymptotic.Count
public import Pascal.Examples.Lower

/-!
# Frequency bounds with the leading constant from adjacent repetitions

The lower bound for six or more occurrences includes the three smaller
entries. The upper bound applies to every set of entries eventually
contained in the Fibonacci family.
-/

@[expose] public section

namespace Singmaster

open Filter Real FibFamily
open scoped Topology goldenRatio

/-- The additive constant includes the entries 120, 210 and 1540. -/
theorem six_count_location {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (log (log X) - log growth - ε) / (4 * log φ) + 2 <
      ({t : ℕ | t ≤ X ∧ 6 ≤ (countedPairs t).ncard}.ncard : ℝ) := by
  filter_upwards [count_location hε, eventually_ge_atTop 3003] with X hx hX
  have hh := six_count hX (indexCount_bracket (by omega : 1 ≤ X)).1
  have h : (indexCount X : ℝ) + 3 ≤
      ({t : ℕ | t ≤ X ∧ 6 ≤ (countedPairs t).ncard}.ncard : ℝ) := by exact_mod_cast hh
  refine lt_of_lt_of_le ?_ h
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (mul_pos (by norm_num) (log_pos one_lt_goldenRatio))]
  linarith [hx.2]

/-- The Fibonacci family supplies the full leading constant in this lower bound. -/
theorem six_count_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (1 / (4 * log φ) - ε) * log (log X) <
      ({t : ℕ | t ≤ X ∧ 6 ≤ (countedPairs t).ncard}.ncard : ℝ) := by
  filter_upwards [indexCount_limit.eventually_const_lt (sub_lt_self _ hε),
    loglog_atTop.eventually (eventually_gt_atTop 0), eventually_ge_atTop 3003] with X hx hp hX
  refine ((lt_div_iff₀ hp).mp hx).trans_le ?_
  exact_mod_cast (Nat.le_add_right (indexCount X) 3).trans
    (six_count hX (indexCount_bracket (by omega : 1 ≤ X)).1)

namespace FibFamily

theorem count_of_eventual_imp {P Q : ℕ → Prop} (h : ∀ᶠ t in atTop, P t → Q t) :
    ∃ T : ℕ, ∀ X : ℕ,
      {t : ℕ | t ≤ X ∧ P t}.ncard ≤ {t : ℕ | t ≤ X ∧ Q t}.ncard + T := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨T, fun X => ?_⟩
  let S := {t : ℕ | t ≤ X ∧ Q t}
  have hf : S.Finite := (Set.finite_Iic X).subset fun _ ht => ht.1
  have hs : {t : ℕ | t ≤ X ∧ P t} ⊆ S ∪ (Finset.range T : Set ℕ) := by
    rintro t ⟨hx,ht⟩
    rcases lt_or_ge t T with hl | hu
    · exact Or.inr (Finset.mem_range.mpr hl)
    · exact Or.inl ⟨hx,hT t hu ht⟩
  have hh := (Set.ncard_le_ncard hs (hf.union (Finset.finite_toSet _))).trans
    (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset, Finset.card_range] at hh
  exact hh

theorem count_of_eventual_subset {P : ℕ → Prop} (h : ∀ᶠ t in atTop, P t → Occurs t) :
    ∃ T : ℕ, ∀ X : ℕ, {t : ℕ | t ≤ X ∧ P t}.ncard ≤ indexCount X + T :=
  count_of_eventual_imp h

theorem count_upper_of_eventual_subset {P : ℕ → Prop} (h : ∀ᶠ t in atTop, P t → Occurs t)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
      ({t : ℕ | t ≤ X ∧ P t}.ncard : ℝ) < (1 / (4 * log φ) + ε) * log (log X) := by
  obtain ⟨T,hT⟩ := count_of_eventual_subset h
  have hh := indexCount_limit.add ((tendsto_const_nhds (x := (T:ℝ))).div_atTop loglog_atTop)
  rw [add_zero] at hh
  filter_upwards [hh.eventually_lt_const (lt_add_of_pos_right _ hε),
    loglog_atTop.eventually (eventually_gt_atTop 0)] with X hx hp
  rw [← add_div, div_lt_iff₀ hp] at hx
  exact lt_of_le_of_lt (by exact_mod_cast hT X) hx

theorem subset_gap {P : ℕ → Prop} (h : ∀ᶠ t in atTop, P t → Occurs t)
    {f : ℕ → ℝ} (hb : ∀ᶠ i : ℕ in atTop, f (value i) < value (i+1)) :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v → P u → P v → f u < v := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  obtain ⟨U,hU⟩ := occurs_gap hb
  refine ⟨max T U, ?_⟩
  intro u v hu huv h₁ h₂
  obtain ⟨hT',hU'⟩ := max_le_iff.mp hu
  exact hU hU' huv (hT u hT' h₁) (hT v (hT'.trans huv.le) h₂)

theorem subset_spacing {P : ℕ → Prop} (h : ∀ᶠ t in atTop, P t → Occurs t)
    {β : ℝ} (hb : ∀ᶠ i : ℕ in atTop, (value i : ℝ)^β < value (i+1)) :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v → P u → P v → (u:ℝ)^β < v :=
  subset_gap (f := fun n => (n:ℝ)^β) h hb

theorem spacing_of_eventual_subset {P : ℕ → Prop} (h : ∀ᶠ t in atTop, P t → Occurs t)
    {β : ℝ} (hb : β < φ^4) :
    ∃ T : ℕ, ∀ ⦃u v : ℕ⦄, T ≤ u → u < v → P u → P v → (u:ℝ)^β < v :=
  subset_spacing h (eventual_value_spacing hb)

end FibFamily
end Singmaster
