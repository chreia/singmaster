module

public import Pascal.Products.AlphabetSizes

/-!
# Integer bounds for one target and a word of helpers

The target and helper transport bounds may be chosen uniformly over
all center and order tags. All Taylor sums are paid for explicitly.
The list alphabet charges are left separate.
-/

@[expose] public section

namespace Singmaster.Products

open Rectangle Majority

variable {x y t H M N e L k u J C D a v m q X Y TA TH EH : ℕ}

theorem Charged.one (ht : 0 < t) : Charged t H 1 := by
  unfold Charged
  rw [one_pow]
  exact Nat.pow_pos ht

theorem Charged.max {x y : ℕ} (hx : Charged t H x) (hy : Charged t H y) :
    Charged t H (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- A uniform positive bound, valid even for an empty collection. -/
noncomputable def uniform {ι : Type*} [Fintype ι] (f : ι → ℕ) :=
  max 1 (Finset.univ.sup f)

theorem le_uniform {ι : Type*} [Fintype ι] (f : ι → ℕ) (i : ι) : f i ≤ uniform f :=
  (Finset.le_sup (f := f) (Finset.mem_univ i)).trans (le_max_right _ _)

theorem uniform_pos {ι : Type*} [Fintype ι] (f : ι → ℕ) : 0 < uniform f :=
  (Nat.zero_lt_one.trans_le (le_max_left _ _))

theorem Charged.uniform_word {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (ht : 0 < t) (h : ∀ i, Charged t H ((f i)^m)) :
    Charged t H ((uniform f)^m) := by
  unfold uniform
  rcases le_total (Finset.univ.sup f) 1 with h₁|h₁
  · rw [max_eq_left h₁, one_pow]
    exact Charged.one ht
  rw [max_eq_right h₁]
  have hs : (Finset.univ : Finset ι).Nonempty := by
    by_contra! hh
    rw [hh] at h₁
    simp at h₁
  exact Charged.sup_word _ _ (fun i _ => h i) hs

noncomputable def letter (J T E : ℕ) : ℕ := T * (taylorCost J * E)

theorem letter_pos (hT : 0 < TA) (hE : 0 < EH) : 0 < letter J TA EH :=
  Nat.mul_pos hT (Nat.mul_pos (taylorCost_pos J) hE)

namespace Grid

variable {A B : Type*} [Fintype A] [Fintype B] (g : Grid A B ℤ)

noncomputable def primaryMax (M N e L u J C D : ℕ) [Fintype (Probe M N e L u C D)] :=
  g.interpolationMax J^3 * g.firstMax M N e L u J C D

theorem primaryMax_pos [Nonempty A] [Nonempty B] (M N e L u J C D : ℕ)
    [Fintype (Probe M N e L u C D)] : 0 < g.primaryMax M N e L u J C D :=
  Nat.mul_pos (Nat.pow_pos (entryMax_pos (g.interpolation_nonzero J)))
    (entryMax_pos (g.first_nonzero M N e L u J C D))

theorem primaryMax_le (M N e L k u J C D : ℕ) [Fintype (Probe M N e L u C D)] :
    g.primaryMax M N e L u J C D ≤ g.ordinaryMax M N e L k u J C D :=
  Nat.mul_le_mul_left _ (le_max_left _ _)

end Grid

theorem OrdinaryTarget.letter_bounds {g : Centers x y} [Fintype (Probe M N e L u C D)]
    (h : OrdinaryTarget g M N e L k u J C D a t) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (b : Budget L k u J C D) (ha : 900 ≤ a)
    (hTA : Charged t (L*u) TA) (hTH : Charged t (L*u) (TH^m))
    (hEH : Charged t (L*u) (EH^m)) (hA : Charged t (L*u) ((taylorCost J)^(m+1))) :
    WordBounds t (L*u) D C (guaranteed t L k u J D)
      (letter J TA (g.primaryMax M N e L u J C D) * (letter J TH EH)^m)
      (letter J TA (g.ordinaryMax M N e L k u J C D) * (letter J TH EH)^m) := by
  apply h.word_bounds hx hy ht b ha hTA hTH hEH hA
  · unfold letter Grid.primaryMax loss
    rw [pow_succ]
    exact le_of_eq (by ring)
  · unfold letter Grid.ordinaryMax loss
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem OrdinaryTarget.letter_bounds_at_height {g : Centers x y}
    [Fintype (Probe M N e L u C D)]
    (h : OrdinaryTarget g M N e L k u J C D a t) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hb : 1 < bits t) (b : Budget L k u J C D) (ha : 900 ≤ a)
    (hT : L*u = dataHeight t) (hc : expThreshold 84 ≤ dataHeight t)
    (hm : 400*(m+1) ≤ dataHeight t)
    (hTA : Charged t (dataHeight t) TA) (hTH : Charged t (dataHeight t) (TH^m))
    (hEH : Charged t (dataHeight t) (EH^m)) :
    WordBounds t (dataHeight t) D C (guaranteed t L k u J D)
      (letter J TA (g.primaryMax M N e L u J C D) * (letter J TH EH)^m)
      (letter J TA (g.ordinaryMax M N e L k u J C D) * (letter J TH EH)^m) := by
  have hJ : J+1 ≤ dataHeight t := by have := budget_order_le b; omega
  have hA := taylorCost_charged ht hb hJ hc hm
  rw [← hT] at hTA hTH hEH hA ⊢
  exact h.letter_bounds hx hy ht b ha hTA hTH hEH hA

end Singmaster.Products
