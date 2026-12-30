module

public import Pascal.Classification.Rigidity
public import Pascal.Direction.Extrema

/-!
# Upper limit and spacing of eightfold entries

Under interior rigidity and sparse uniqueness, the upper limit is eight
exactly when unbounded Fibonacci indices have an additional left column.
The eightfold entries eventually grow faster than successive squares.
-/

@[expose] public section

namespace Singmaster.Classification

open Filter FibFamily Directions

theorem Exceptional.occurs {t : ℕ} (e : Exceptional t) : Occurs t := by
  obtain ⟨i,hi,rfl,_⟩ := e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact occurs_iff.mpr ⟨j,rfl⟩

theorem frequently_exceptional_iff :
    (∃ᶠ t in atTop, Exceptional t) ↔ ∀ B : ℕ, ∃ i : ℕ, B < i ∧ Extra i := by
  rw [frequently_atTop]
  constructor
  · intro h B
    obtain ⟨t,ht,i,_,rfl,he⟩ := h (value (B+1))
    exact ⟨i,value_mono.le_iff_le.mp ht,he⟩
  · intro h T
    obtain ⟨i,hi,he⟩ := h T
    exact ⟨value i,hi.le.trans (value_mono.id_le i),i,by omega,rfl,he⟩

private theorem eight_iff_frequently {f : ℕ → ℕ}
    (h : ∀ᶠ t in atTop, f t ≤ 6 ∨ f t = 8) :
    limsup f atTop = 8 ↔ ∃ᶠ t in atTop, f t = 8 := by
  have hu : ∀ᶠ t in atTop, f t ≤ 8 := h.mono fun _ h' => by omega
  have bdd := isBoundedUnder_of_eventually_le hu
  have cobdd := isCoboundedUnder_le_of_le atTop (f := f) (fun _ => Nat.zero_le _)
  constructor
  · intro h₈
    by_contra hn
    have h₆ := h.and (not_frequently.mp hn)
    have hl := limsup_le_of_le cobdd (h₆.mono fun _ ht => ht.1.resolve_right ht.2)
    omega
  · intro hf
    exact le_antisymm (limsup_le_of_le cobdd hu)
      (le_limsup_of_frequently_le (hf.mono fun _ ht => ht.ge) bdd)

theorem limsup_eight_iff_frequently (hs : Affine.FullSparse) :
    limsup (fun t => (countedPairs t).ncard) atTop = 8 ↔
      ∃ᶠ t in atTop, (countedPairs t).ncard = 8 :=
  eight_iff_frequently (eventually_atTop.mpr (Affine.eventual_six_or_eight hs))

variable (hr : InteriorRigidity) (hs : Affine.FullSparse)
include hr hs

theorem limsup_eight_iff :
    limsup (fun t => (countedPairs t).ncard) atTop = 8 ↔
      ∀ B : ℕ, ∃ i : ℕ, B < i ∧ Extra i := by
  obtain ⟨T,hT⟩ := eventual_exceptional hr hs
  rw [limsup_eight_iff_frequently hs,← frequently_exceptional_iff]
  exact frequently_congr ((eventually_ge_atTop T).mono fun t ht => (hT t ht).2)

theorem limsup_eight_iff_infinite :
    limsup (fun t => (countedPairs t).ncard) atTop = 8 ↔ {i : ℕ | Extra i}.Infinite := by
  rw [limsup_eight_iff hr hs,Set.infinite_iff_exists_gt]
  simp only [Set.mem_ofPred_eq,and_comm]

theorem limsup_six_iff :
    limsup (fun t => (countedPairs t).ncard) atTop = 6 ↔ {i : ℕ | Extra i}.Finite := by
  rw [← Set.not_infinite,← limsup_eight_iff_infinite hr hs]
  have := (Affine.extrema hs).2
  omega

theorem limsup_six_iff_eventually :
    limsup (fun t => (countedPairs t).ncard) atTop = 6 ↔
      ∀ᶠ i in atTop, (countedPairs (value i)).ncard = 6 := by
  obtain ⟨I,hI⟩ := eventual_fibonacci_iff hr hs
  rw [limsup_six_iff hr hs]
  constructor
  · intro h
    obtain ⟨B,hB⟩ := h.bddAbove
    refine eventually_atTop.mpr ⟨max I (B+1),?_⟩
    intro i hi
    exact (hI i (by omega)).2.mpr (fun he => (show B < i by omega).not_ge (hB he))
  · intro h
    obtain ⟨J,hJ⟩ := eventually_atTop.mp h
    apply (Set.finite_Iio (max I J)).subset
    intro i he
    change i < max I J
    apply lt_of_not_ge
    intro hi
    exact (hI i (by omega)).2.mp (hJ i (by omega)) he

/-- The Fibonacci subsequence realizes the entire upper limit. -/
theorem limsup_fibonacci :
    limsup (fun i => (countedPairs (value i)).ncard) atTop =
      limsup (fun t => (countedPairs t).ncard) atTop := by
  obtain ⟨I,hI⟩ := eventual_fibonacci hs
  have h : ∀ᶠ i in atTop, (countedPairs (value i)).ncard ≤ 6 ∨
      (countedPairs (value i)).ncard = 8 :=
    (eventually_ge_atTop I).mono fun i hi => (hI i hi).imp_left Eq.le
  rcases (Affine.extrema hs).2 with h₆ | h₈
  · rw [h₆]
    exact (limsup_congr (v := fun _ => 6) ((limsup_six_iff_eventually hr hs).mp h₆)).trans
      (limsup_const 6)
  rw [h₈]
  apply (eight_iff_frequently h).mpr
  obtain ⟨J,hJ⟩ := eventual_fibonacci_iff hr hs
  apply frequently_atTop.mpr
  intro B
  obtain ⟨i,hi,he⟩ := (limsup_eight_iff hr hs).mp h₈ (max J B)
  exact ⟨i,by omega,(hJ i (by omega)).1.mpr he⟩

theorem eventual_spacing :
    ∃ T : ℕ, ∀ ⦃t u : ℕ⦄, T ≤ t → t < u →
      (countedPairs t).ncard = 8 → (countedPairs u).ncard = 8 → t^2 < u := by
  obtain ⟨T,hT⟩ := eventual_exceptional hr hs
  refine ⟨T,?_⟩
  intro t u ht htu h₁ h₂
  obtain ⟨i,_,rfl,_⟩ := (hT t ht).2.mp h₁
  obtain ⟨j,_,rfl,_⟩ := (hT u (ht.trans htu.le)).2.mp h₂
  exact (square_lt_next i).trans_le (value_mono.monotone (value_mono.lt_iff_lt.mp htu))

theorem eventual_count_upper :
    ∃ T : ℕ, ∀ ⦃B X : ℕ⦄, X ≤ 2^(4*6^B) →
      {t : ℕ | T ≤ t ∧ t < X ∧ (countedPairs t).ncard = 8}.ncard ≤ B := by
  obtain ⟨T,hT⟩ := eventual_exceptional hr hs
  refine ⟨T,?_⟩
  intro B X hX
  have hfin : {t : ℕ | t < X ∧ Occurs t}.Finite :=
    (Set.finite_Iio X).subset fun _ h => h.1
  refine (Set.ncard_le_ncard ?_ hfin).trans (count_upper hX)
  rintro t ⟨ht,hu,he⟩
  exact ⟨hu,((hT t ht).2.mp he).occurs⟩

end Singmaster.Classification
