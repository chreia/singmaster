module

public import Pascal.Frequencies.Counts
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Counting a fixed column up to the value X

A column count differs from the integer kth root of k! X by at most
2k minus one. Successive column counts decrease, allowing the omitted
columns to be bounded by their first term times their number.
-/

@[expose] public section

namespace Singmaster.Frequencies

open Finset

variable {X n k m r : ℕ}

def rows (X k : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun n => 2*k ≤ n ∧ n.choose k ≤ X

def column (X k : ℕ) := (rows X k).card

def columns (X r : ℕ) := ∑ k ∈ Icc 2 r, column X k

def root (X k : ℕ) := Nat.nthRoot k (k.factorial * X)

def roots (X r : ℕ) := ∑ k ∈ Icc 2 r, root X k

@[simp] theorem mem_rows (hk : 0 < k) :
    n ∈ rows X k ↔ 2*k ≤ n ∧ n.choose k ≤ X := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
  have x : Left (n.choose k) n k := ⟨⟨hk,by have := h.1; omega,rfl⟩,h.1⟩
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (x.row_le.trans h.2)),h⟩

theorem column_empty (hk : 0 < k) (h : Nat.log2 X < k) : column X k = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨ha,hb⟩ := (mem_rows hk).mp hn
  exact h.not_ge (index_le (show Left (n.choose k) n k from
    ⟨⟨hk,by omega,rfl⟩,ha⟩) hb)

theorem total_columns (X : ℕ) : total X = columns X (Nat.log2 X) := by
  let R := ((range (X+1)) ×ˢ Icc 2 (Nat.log2 X)).filter fun p =>
    2*p.2 ≤ p.1 ∧ p.1.choose p.2 ≤ X
  let f := fun p : ℕ × ℕ => p.1.choose p.2
  have hf (t) (ht : t ∈ range (X+1)) :
      positions t = R.filter (fun p => f p = t) := by
    have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
    ext ⟨n,k⟩
    rw [mem_positions]
    constructor
    · rintro ⟨x,hk⟩
      have hn := x.row_le.trans ht'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hn), mem_Icc.mpr ⟨hk,index_le x ht'⟩⟩,
        x.2,x.1.2.2.le.trans ht'⟩,x.1.2.2⟩
    · intro h
      obtain ⟨h,he⟩ := mem_filter.mp h
      obtain ⟨h,hn,_⟩ := mem_filter.mp h
      have hk : 2 ≤ k := (mem_Icc.mp (mem_product.mp h).2).1
      change 2*k ≤ n at hn
      exact ⟨⟨⟨by omega,by omega,he⟩,hn⟩,hk⟩
  have hR : R.filter (fun p => f p ∈ range (X+1)) = R :=
    filter_true_of_mem fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2.2)
  unfold total
  rw [sum_congr rfl (fun t ht => congrArg Finset.card (hf t ht)),
    sum_card_fiberwise_eq_card_filter, hR]
  unfold R columns column rows
  rw [card_filter, sum_product, sum_comm]
  exact sum_congr rfl fun _ _ => (card_filter _ _).symm

private theorem choose_mono (h : k ≤ m) (hn : 2*m ≤ n) : n.choose k ≤ n.choose m := by
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem column_anti (h : k ≤ m) (X : ℕ) : column X m ≤ column X k := by
  apply card_le_card
  intro n hn
  obtain ⟨hx,ha,hb⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hx,by omega,(choose_mono h ha).trans hb⟩

theorem column_le (hk : 0 < k) (X : ℕ) : column X k ≤ root X k := by
  have h : rows X k ⊆ Icc (2*k) (root X k+k-1) := by
    intro n hn
    obtain ⟨ha,hb⟩ := (mem_rows hk).mp hn
    have hu : n+1-k ≤ root X k := by
      apply (Nat.le_nthRoot_iff hk.ne').mpr
      apply (Nat.pow_sub_le_descFactorial n k).trans
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ hb
    exact mem_Icc.mpr ⟨ha,by omega⟩
  exact (card_le_card h).trans (by rw [Nat.card_Icc]; omega)

theorem root_le (hk : 0 < k) (X : ℕ) : root X k ≤ column X k + (2*k-1) := by
  have h : Icc (2*k) (root X k) ⊆ rows X k := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    refine (mem_rows hk).mpr ⟨ha,Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)⟩
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow n k).trans ((Nat.le_nthRoot_iff hk.ne').mp hb)
  have hc := card_le_card h
  rw [Nat.card_Icc] at hc
  unfold column
  omega

theorem columns_le_roots (X r : ℕ) : columns X r ≤ roots X r :=
  sum_le_sum fun k hk => column_le (show 0 < k from (by have := (mem_Icc.mp hk).1; omega)) X

theorem roots_le_columns (X r : ℕ) : roots X r ≤ columns X r + r*r := by
  induction r with
  | zero => simp [roots,columns]
  | succ r ih =>
    by_cases h : 2 ≤ r+1
    · unfold columns roots at ih ⊢
      rw [sum_Icc_succ_top h, sum_Icc_succ_top h, Nat.succ_mul, Nat.mul_succ]
      have := root_le (show 0 < r+1 by omega) X
      omega
    · have h' : r = 0 := by omega
      simp [h',roots,columns]

theorem columns_split (X r : ℕ) :
    total X = columns X r +
      ∑ k ∈ Icc 2 (Nat.log2 X) with r < k, column X k := by
  have h : (Icc 2 (Nat.log2 X)).filter (fun k => k ≤ r) ⊆ Icc 2 r :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have he : ∑ k ∈ Icc 2 (Nat.log2 X) with k ≤ r, column X k = columns X r := by
    refine sum_subset h fun k hk hnot => ?_
    simp only [mem_filter,mem_Icc] at hnot
    obtain ⟨hl,hr⟩ := mem_Icc.mp hk
    exact column_empty (by omega) (by omega)
  have hh := sum_filter_add_sum_filter_not (Icc 2 (Nat.log2 X)) (fun k => k ≤ r) (column X)
  simp only [not_le,he] at hh
  exact (total_columns X).trans hh.symm

theorem columns_le_total (X r : ℕ) : columns X r ≤ total X := by
  rw [columns_split X r]
  exact Nat.le_add_right ..

theorem total_le_columns (X r : ℕ) :
    total X ≤ columns X r + (Nat.log2 X-1)*column X (r+1) := by
  rw [columns_split X r]
  apply Nat.add_le_add_left
  let S := (Icc 2 (Nat.log2 X)).filter (fun k => r < k)
  have h : S.card ≤ Nat.log2 X-1 := (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have ht := sum_le_card_nsmul S (column X) (column X (r+1)) fun k hk =>
    column_anti (show r+1 ≤ k from (mem_filter.mp hk).2) X
  exact ht.trans (Nat.mul_le_mul_right _ h)

end Singmaster.Frequencies
