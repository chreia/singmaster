module

public import Pascal.Examples.First
public import Pascal.Examples.Frequency
public import Pascal.Examples.Second

/-!
# Lower bounds for uniform and eventual multiplicity estimates

The entry 3003 forces every uniform bound to be at least eight.
The adjacent-row Fibonacci family forces every eventual bound to be
at least six, regardless of the cutoff.
-/

@[expose] public section

namespace Singmaster

/-- The first positive parameter already gives the eightfold example. -/
theorem FibFamily.first_value : FibFamily.value 1 = 3003 := by decide

/-- The first repetition at the specified adjacent positions is 3003. -/
theorem first_adjacent : IsLeast {t : ℕ | FibFamily.Occurs t} 3003 := by
  refine ⟨FibFamily.occurs_iff.mpr ⟨0, FibFamily.first_value⟩, ?_⟩
  intro t ht
  obtain ⟨i, rfl⟩ := FibFamily.occurs_iff.mp ht
  exact FibFamily.first_value.symm.le.trans (FibFamily.value_mono.monotone (Nat.succ_pos i))

/-- All entries through 3003 with more than four occurrences. -/
theorem repeated_through_3003 :
    {t : ℕ | t ≤ 3003 ∧ 4 < (countedPairs t).ncard} = {120,210,1540,3003} := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases lt_trichotomy t 3003 with ht | rfl | ht
  · have := multiplicity_below_3003 ht
    have := six_below_3003 ht
    omega
  · simp [exact_3003]
  · omega

/-- The first integer to have at least six occurrences is 120. -/
theorem first_six : IsLeast {t : ℕ | 6 ≤ (countedPairs t).ncard} 120 := by
  constructor
  · exact ((six_below_3003 (t := 120) (by decide)).mpr (.inl rfl)).ge
  intro t ht
  change 6 ≤ (countedPairs t).ncard at ht
  by_contra! h
  have := multiplicity_below_3003 (show t < 3003 by omega)
  omega

/-- A uniform upper bound must allow the eight positions of 3003. -/
theorem eight_required {C : ℕ} (h : ∀ t > 1, (countedPairs t).ncard ≤ C) : 8 ≤ C :=
  eight_3003.trans (h 3003 (by decide))

/-- An eventual upper bound still has to allow six positions. -/
theorem six_le_eventual_bound {B C : ℕ}
    (h : ∀ t ≥ B, (countedPairs t).ncard ≤ C) : 6 ≤ C := by
  obtain ⟨t,ht,h₆⟩ := frequently_six B
  exact h₆.trans (h t ht)

/-- The three earlier values are disjoint from the adjacent family. -/
theorem six_count {B X : ℕ} (hX : 3003 ≤ X) (hB : FibFamily.value B ≤ X) :
    B + 3 ≤ {t : ℕ | t ≤ X ∧ 6 ≤ (countedPairs t).ncard}.ncard := by
  let A : Finset ℕ := {120,210,1540}
  let S := {t : ℕ | t ≤ X ∧ 6 ≤ (countedPairs t).ncard}
  let F := {t : ℕ | t ≤ FibFamily.value B ∧ FibFamily.Occurs t}
  have hf : S.Finite := (Finset.finite_toSet (Finset.range (X+1))).subset
    (fun _ ht => Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1))
  have hfs : F ⊆ S := fun _ ht => ⟨ht.1.trans hB,ht.2.six⟩
  have ha : ∀ t ∈ A, t = 120 ∨ t = 210 ∨ t = 1540 := by simp [A]
  have hd : Disjoint F (A : Set ℕ) := by
    refine Set.disjoint_left.mpr fun t ht hm => ?_
    have hge : 3003 ≤ t := first_adjacent.2 ht.2
    have := ha t hm
    omega
  have hs : F ∪ (A : Set ℕ) ⊆ S := by
    rintro t (ht | ht)
    · exact hfs ht
    · have := ha t ht
      exact ⟨by omega, ((six_below_3003 (by omega)).mpr this).ge⟩
  have hc := Set.ncard_le_ncard hs hf
  rw [Set.ncard_union_eq hd (hf.subset hfs) (Finset.finite_toSet _),
      Set.ncard_coe_finset, show A.card = 3 by decide] at hc
  exact (Nat.add_le_add_right (FibFamily.count B).ge 3).trans hc

/-- Combining the family and the three smaller entries gives a lower
bound at each explicit threshold. -/
theorem six_count_power {B X : ℕ} (h : 2^(15 * 7^B) ≤ X) :
    B + 4 ≤ {t : ℕ | t ≤ X ∧ 6 ≤ (countedPairs t).ncard}.ncard := by
  have hB := (FibFamily.value_lt B).le.trans h
  have h₀ : 3003 ≤ FibFamily.value (B+1) :=
    FibFamily.first_value.symm.le.trans (FibFamily.value_mono.monotone (Nat.succ_pos B))
  exact six_count (h₀.trans hB) hB

end Singmaster

