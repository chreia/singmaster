module

public import Pascal.Products.WordHeight

/-!
# Ordinary matrix factors in the repeated word

The same maximum applies to a disjoint difference row as to the two
individual blocks. Repeated helper factors may range over different
moduli, with a single uniform bound carrying the stated allowance.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {x y t H M N e L k u J C D a v m q X Y : ℕ}

theorem le_entryMax {I P : Type*} [Fintype I] [Fintype P] (F : I → P → ℤ) (i : I) (p : P) :
    (F i p).natAbs ≤ entryMax F :=
  Finset.le_sup (f := fun z : I × P => (F z.1 z.2).natAbs) (Finset.mem_univ (i,p))

namespace Grid

variable {A B : Type*} [Fintype A] [Fintype B] (g : Grid A B ℤ)

noncomputable def firstMax (M N e L u J C D : ℕ) [Fintype (Probe M N e L u C D)] : ℕ :=
  entryMax (fun i : (A × B) × Jet J => g.firstEntry M N e L u C D i)

noncomputable def secondMax (M N e L k u J C D : ℕ) [Fintype (Probe M N e L u C D)] : ℕ :=
  entryMax (fun i : (A × B) × Jet J => g.secondEntry M N e L k u C D i)

noncomputable def probeMax (M N e L k u J C D : ℕ) [Fintype (Probe M N e L u C D)] : ℕ :=
  max (g.firstMax M N e L u J C D) (g.secondMax M N e L k u J C D)

noncomputable def ordinaryMax (M N e L k u J C D : ℕ) [Fintype (Probe M N e L u C D)] : ℕ :=
  g.interpolationMax J ^ 3 * g.probeMax M N e L k u J C D

theorem difference_le [Fintype (Probe M N e L u C D)]
    (i : (A × B) × Jet J) (p : Probe M N e L u C D) :
    (g.firstEntry M N e L u C D i p - g.secondEntry M N e L k u C D i p).natAbs ≤
      g.probeMax M N e L k u J C D := by
  have h₁ := le_entryMax (fun z : (A × B) × Jet J => g.firstEntry M N e L u C D z) i p
  have h₂ := le_entryMax (fun z : (A × B) × Jet J => g.secondEntry M N e L k u C D z) i p
  unfold probeMax firstMax secondMax
  cases p with
  | inl s =>
    rw [show g.secondEntry M N e L k u C D i (Sum.inl s) = 0 from rfl, sub_zero]
    exact h₁.trans (le_max_left _ _)
  | inr s =>
    rw [show g.firstEntry M N e L u C D i (Sum.inr s) = 0 from rfl, zero_sub, Int.natAbs_neg]
    exact h₂.trans (le_max_right _ _)

end Grid

theorem OrdinaryHelper.charged [Fintype (Probe M N e L u C D)] {g f : Centers x y}
    (h : OrdinaryHelper g f M N e L k u J C D v t q)
    (ht : 0 < t) (b : Budget L k u J C D) (hv : 0 < v) (hm : 100*m*(D+C+12) ≤ v) :
    Charged t (L*u) ((f.ordinaryMax M N e L k u J C D)^m) := by
  obtain ⟨hE,hF,hG⟩ := h.size.absorb h.base
  have hJ : J+1 ≤ L*u := by have := budget_order_le b; omega
  exact Charged.helper_word ht hv hm hJ hE hF hG

/-- The pointwise maximum over helpers may be used in every position. -/
theorem Charged.sup_word {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ S, Charged t H ((f i)^m)) (hs : S.Nonempty) :
    Charged t H ((S.sup f)^m) := by
  obtain ⟨i,hi,he⟩ := S.exists_mem_eq_sup hs f
  rw [he]
  exact h i hi

/-- Integer envelope shared between the two comparisons. -/
def loss (E TA TH EH A : ℕ) := E^3 * TA * TH * EH * A

/-- Divisor guaranteed in every entry of the target second block. -/
def guaranteed (t L k u J D : ℕ) := t^(exponent L k u J D - J)

theorem OrdinaryTarget.word_bounds {g : Centers x y} [Fintype (Probe M N e L u C D)]
    (hx : 0 < x) (hy : 0 < y)
    (h : OrdinaryTarget g M N e L k u J C D a t)
    (ht : 0 < t) (b : Budget L k u J C D) (ha : 900 ≤ a)
    {TA TH EH A : ℕ} (hTA : Charged t (L*u) TA) (hTH : Charged t (L*u) TH)
    (hEH : Charged t (L*u) EH) (hA : Charged t (L*u) A)
    (hX : X ≤ g.firstMax M N e L u J C D * loss (g.interpolationMax J) TA TH EH A)
    (hY : Y ≤ g.probeMax M N e L k u J C D * loss (g.interpolationMax J) TA TH EH A) :
    WordBounds t (L*u) D C (guaranteed t L k u J D) X Y := by
  have hnx : Nonempty (Fin x) := ⟨⟨0,hx⟩⟩
  have hny : Nonempty (Fin y) := ⟨⟨0,hy⟩⟩
  obtain ⟨_,hE⟩ := h.size.interpolation_bound g
  have hJ : J+1 ≤ L*u := by have := budget_order_le b; omega
  have h₁ := Charged.target_interpolation ht ha hJ hE
  have hW := Charged.five h₁ hTA hTH hEH hA
  obtain ⟨i,p,hp⟩ := entryMax_eq (g.first_nonzero M N e L u J C D)
  have hs : (g.firstMax M N e L u J C D)^30 * t^(7*(L*u)) ≤ (guaranteed t L k u J D)^30 := by
    rw [Grid.firstMax,hp]
    exact h.size.saving i p
  have hg : guaranteed t L k u J D ≤ t^(D*(L*u)) :=
    Nat.pow_le_pow_right ht ((Nat.sub_le _ _).trans Budget.exponent_upper)
  exact WordBounds.of_loss ht hs hg (entryMax_le h.size.second) hW hX hY

end Singmaster.Products
