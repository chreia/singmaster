module

public import Pascal.Pair.Main
public import Pascal.Grid.Sequential
public import Pascal.Compact

/-!
# From sparse pairs to congruent polynomial representatives

All degrees are uniform in the choice of the two window widths. The prime
can be chosen after the ordinary integer data.
-/

@[expose] public section
namespace Singmaster

open Contact.Elimination Graph Products Pair

variable {t n N k m : ℕ}

/-- On every allowed pair of windows there is a low representative
and one with a larger prescribed multiplicity. Both have bounded degrees
in the remaining variables. -/
def WindowPairs (D U : ℕ) (h : Left t n k) (H : Left t N m) : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ (r s : ℕ) (hr : r ≤ k) (hs : s ≤ m), k+r ≤ m+s →
    ∃ a b : Contact.Jet (ZMod p), Paired p (k+r) (m+s) D U a b ∧
      ∀ (i : Fin (r+1)) (j : Fin (s+1)),
        centerMap p (RingHom.id (ZMod p)) (targetRow h hr i) (targetRow H hs j) 0 a ≠ 0

/-- Arithmetic assertion still required to conclude uniformity. -/
def PairExclusion : Prop :=
  ∀ D U : ℕ, ∀ t n N k m : ℕ → ℕ,
    (∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, B ≤ k i) →
    (∀ i, k i < m i) →
    (∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, k i ^ B < n i) →
    (∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, m i ^ B < N i) →
    ∀ (h : ∀ i, Left (t i) (n i) (k i)) (H : ∀ i, Left (t i) (N i) (m i)),
      (∃ I : ℕ, ∀ i ≥ I, WindowPairs D U (h i) (H i)) → False

theorem windowPairs_of_far (h : Left t n k) (H : Left t N m)
    (hk : 1000 ≤ k) (hm : 250000 * contactBudget ≤ m)
    (hfar : ¬ ∃ w, NearLine (2000 * contactBudget) m n N w)
    {D : ℕ} (hD : 3 * contactBudget ≤ D + 135) :
    WindowPairs D (totalBudget contactBudget D) h H := by
  refine ⟨Grid.transferThreshold contactBudget (2*k) (2*m) n N, ?_⟩
  intro p _ hp r s hr hs hrs
  exact Pair.exists_window h H hr hs (hk.trans (Nat.le_add_right _ _)) hrs
    (hm.trans (Nat.le_add_right _ _))
    ((Grid.transferThreshold_mono (by omega) (by omega)).trans_lt hp) hfar hD

theorem PairExclusion.sparse (he : PairExclusion) : SparseLinesSeq := by
  intro t n N k m hg hkm hn hN h
  by_contra hfar
  let D := 3 * contactBudget - 135
  apply he D (totalBudget contactBudget D) t n N k m hg hkm hn hN
    (fun i => (h i).1) (fun i => (h i).2)
  obtain ⟨I, hI⟩ := hg 1000
  obtain ⟨J, hJ⟩ := hg (250000 * contactBudget)
  obtain ⟨K, hK⟩ := Grid.eventually_far hfar (2000 * contactBudget)
  refine ⟨max (max I J) K, fun i hi => ?_⟩
  exact windowPairs_of_far (h i).1 (h i).2 (hI i (by omega))
    ((hJ i (by omega)).trans (hkm i).le) (hK i (by omega)) (by decide)

end Singmaster
