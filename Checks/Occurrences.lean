import FormalConjectures.Wikipedia.Singmaster

/-! Independent consumer tests. The first statement avoids set-builder,
   arithmetic, order, product, cardinality and existential notation. -/
namespace IndependentStatement

theorem explicitTarget :
    @Exists Nat (fun C => ∀ t : Nat, Nat.lt (Nat.succ Nat.zero) t →
      And
        (Set.Finite (Set.ofPred (fun p : Prod Nat Nat =>
          And (Nat.le (Nat.succ Nat.zero) (Prod.snd p))
            (And (Nat.lt (Prod.snd p) (Prod.fst p))
              (Eq (Nat.choose (Prod.fst p) (Prod.snd p)) t)))))
        (Nat.le (Set.ncard (Set.ofPred (fun p : Prod Nat Nat =>
          And (Nat.le (Nat.succ Nat.zero) (Prod.snd p))
            (And (Nat.lt (Prod.snd p) (Prod.fst p))
              (Eq (Nat.choose (Prod.fst p) (Prod.snd p)) t))))) C)) :=
  _root_.Singmaster.singmaster

def allPairs (t : Nat) : Set (Prod Nat Nat) :=
  Set.ofPred (fun p => Eq (Nat.choose (Prod.fst p) (Prod.snd p)) t)

theorem allPairs_eq (t : Nat) (ht : 2 ≤ t) :
    allPairs t = _root_.Singmaster.solutions t := by
  apply Set.ext
  intro p
  rcases p with ⟨n, k⟩
  change Nat.choose n k = t ↔ (1 ≤ k ∧ k < n ∧ Nat.choose n k = t)
  refine ⟨fun h => ⟨?_, ?_, h⟩, fun h => h.2.2⟩
  · by_contra hk
    have hz : k = 0 := by omega
    rw [hz, Nat.choose_zero_right] at h
    omega
  · by_contra hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hk) with he | he
    · rw [he, Nat.choose_self] at h
      omega
    · rw [Nat.choose_eq_zero_of_lt he] at h
      omega

theorem unrestricted :
    ∃ C : Nat, ∀ t : Nat, 2 ≤ t →
      Set.Finite (allPairs t) ∧ Set.ncard (allPairs t) ≤ C := by
  obtain ⟨C, h⟩ := _root_.Singmaster.singmaster
  refine ⟨C, fun t ht => ?_⟩
  rw [allPairs_eq t ht]
  exact h t ht

/-- No restriction on row, column, symmetry, or ambient finite box. -/
theorem arbitraryDistinctOccurrences :
    ∃ C : Nat, ∀ t : Nat, 2 ≤ t → ∀ N : Nat, ∀ f : Fin N → Nat × Nat,
      Function.Injective f → (∀ i, Nat.choose (f i).1 (f i).2 = t) → N ≤ C := by
  obtain ⟨C, h⟩ := unrestricted
  refine ⟨C, fun t ht N f hf hs => ?_⟩
  have incl : Set.range f ⊆ allPairs t := by
    rintro _ ⟨i, rfl⟩
    exact hs i
  have bound := (Set.ncard_le_ncard incl (h t ht).1).trans (h t ht).2
  rw [Set.ncard_range_of_injective hf, Nat.card_fin] at bound
  exact bound

theorem countByRecurrence :
  @Exists Nat (fun C =>
    ∀ A : Nat → Nat → Nat,
      (∀ i : Nat, Eq (A i Nat.zero) (Nat.succ Nat.zero)) →
      (∀ j : Nat, Eq (A Nat.zero (Nat.succ j)) Nat.zero) →
      (∀ i j : Nat, Eq (A (Nat.succ i) (Nat.succ j)) (Nat.add (A i j) (A i (Nat.succ j)))) →
      ∀ t : Nat, Nat.le (Nat.succ (Nat.succ Nat.zero)) t →
      ∀ N : Nat, ∀ n k : Nat → Nat,
        (∀ i j : Nat, Nat.lt i N → Nat.lt j N → Eq (n i) (n j) → Eq (k i) (k j) → Eq i j) →
        (∀ i : Nat, Nat.lt i N → Eq (A (n i) (k i)) t) →
        Nat.le N C) := by
  obtain ⟨C, hc⟩ := arbitraryDistinctOccurrences
  refine ⟨C, fun A hleft htop hpascal t ht N n k hinj hval => ?_⟩
  have eq : ∀ i j : Nat, A i j = Nat.choose i j := by
    intro i
    induction i with
    | zero =>
      intro j
      cases j with
      | zero => exact (hleft 0).trans (Nat.choose_zero_right 0).symm
      | succ j => exact (htop j).trans (Nat.choose_zero_succ j).symm
    | succ i ih =>
      intro j
      cases j with
      | zero => exact (hleft _).trans (Nat.choose_zero_right _).symm
      | succ j =>
        rw [hpascal, ih, ih]
        exact (Nat.choose_succ_succ i j).symm
  refine hc t ht N (fun i => (n i.val, k i.val)) ?_ ?_
  · intro i j hij
    exact Fin.ext (hinj _ _ i.isLt j.isLt (congrArg Prod.fst hij) (congrArg Prod.snd hij))
  · intro i
    exact (eq (n i.val) (k i.val)).symm.trans (hval _ i.isLt)

theorem explicitBound (t : Nat) :
    (Singmaster.solutions t).ncard ≤ Singmaster.Numerals.bound :=
  Singmaster.Numerals.bound_all t

theorem duplicateAmongOccurrences :
  let A : Nat → Nat → Nat :=
    Nat.rec (motive := fun _index => Nat → Nat)
      (Nat.rec (motive := fun _index => Nat) (Nat.succ Nat.zero) (fun _entry _prior => Nat.zero))
      (fun _row prev => Nat.rec (motive := fun _index => Nat) (Nat.succ Nat.zero)
        (fun j _prior => Nat.add (prev j) (prev (Nat.succ j))))
  @Exists Nat (fun C =>
    ∀ t : Nat, Nat.le (Nat.succ (Nat.succ Nat.zero)) t →
    ∀ n k : Nat → Nat,
      (∀ i : Nat, Nat.le i C → Eq (A (n i) (k i)) t) →
      @Exists Nat (fun i => @Exists Nat (fun j =>
        And (Nat.lt i j) (And (Nat.le j C) (And (Eq (n i) (n j)) (Eq (k i) (k j))))))) := by
  intro A
  obtain ⟨C, hc⟩ := countByRecurrence
  have hleft : ∀ i, A i 0 = 1 := by
    intro i
    cases i <;> rfl
  have htop : ∀ j, A 0 (Nat.succ j) = 0 := by
    intro j
    rfl
  have hpascal : ∀ i j, A (Nat.succ i) (Nat.succ j) = A i j + A i (Nat.succ j) := by
    intro i j
    rfl
  refine ⟨C, fun t ht n k hval => ?_⟩
  by_contra hn
  have hlt := hc A hleft htop hpascal t ht (Nat.succ C) n k
  apply Nat.not_succ_le_self C
  refine hlt ?_ (fun i hi => hval i (Nat.le_of_lt_succ hi))
  intro i j hi hj h1 h2
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hn ⟨i, j, hij, Nat.le_of_lt_succ hj, h1, h2⟩)
  · exact hij
  · exact False.elim (hn ⟨j, i, hij, Nat.le_of_lt_succ hi, h1.symm, h2.symm⟩)

end IndependentStatement

#print axioms IndependentStatement.explicitTarget
#print axioms IndependentStatement.unrestricted
#print axioms IndependentStatement.arbitraryDistinctOccurrences
#print axioms IndependentStatement.countByRecurrence
#print axioms IndependentStatement.explicitBound
#print axioms IndependentStatement.duplicateAmongOccurrences
