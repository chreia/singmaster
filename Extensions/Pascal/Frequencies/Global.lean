module

public import Pascal.Frequencies.Expansion

/-!
# Global frequency bounds

Increasing the exponent absorbs the fixed initial threshold. This yields
a single polynomial bound valid from the first row, while the estimates
using the original exponent retain their smaller eventual degree.
-/

@[expose] public section

namespace Singmaster.Frequencies

variable {D B t X : ℕ}

theorem SparseAt.global (h : SparseAt D B) : SparseAt (max D B) 0 := by
  intro t n N k m _ x y hk hkm hn hN
  have ht : B ≤ t := by
    calc
      B ≤ 2^B := Nat.lt_two_pow_self.le
      _ ≤ k^B := Nat.pow_le_pow_left hk _
      _ ≤ k^(max D B) := Nat.pow_le_pow_right x.1.1 (le_max_right _ _)
      _ ≤ t := hn.le.trans x.row_le
  exact h ht x y hk hkm
    ((Nat.pow_le_pow_right x.1.1 (le_max_left D B)).trans_lt hn)
    ((Nat.pow_le_pow_right y.1.1 (le_max_left D B)).trans_lt hN)

theorem column_identity (X : ℕ) :
    columns X (Nat.log2 X) = atLeast 4 X + exactly 3 X + excess X := by
  rw [← total_columns,total_identity]

theorem column_difference (X : ℕ) :
    columns X (Nat.log2 X) - atLeast 4 X = exactly 3 X + excess X := by
  rw [column_identity]
  omega

theorem global_witness (hs : Affine.FullSparse) :
    ∃ D : ℕ, ∀ ⦃X t : ℕ⦄, t ≤ X → 5 ≤ (countedPairs t).ncard →
      ∃ n k, Left t n k ∧ 2 ≤ k ∧ k ≤ Nat.log2 X ∧ n ≤ k^D ∧ n ≤ (Nat.log2 X)^D := by
  obtain ⟨D,B,h⟩ := full_sparse.mp hs
  refine ⟨max D B,?_⟩
  intro X t ht hc
  obtain ⟨n,k,x,hk,hn⟩ := h.global.dense_of_five (Nat.zero_le _) hc
  exact ⟨n,k,x,hk,index_le x ht,hn,hn.trans (Nat.pow_le_pow_left (index_le x ht) _)⟩

theorem global_counts (hs : Affine.FullSparse) :
    ∃ D : ℕ, ∀ X : ℕ,
      atLeast 5 X ≤ (Nat.log2 X-1)*(Nat.log2 X)^D ∧
      (∑ t ∈ Finset.range (X+1), ((countedPairs t).ncard - 4)) ≤
        2*((Nat.log2 X-1)*(Nat.log2 X)^D) ∧
      columns X (Nat.log2 X) - atLeast 4 X ≤
        (Nat.log2 X-1)*(1+(Nat.log2 X)^D) ∧
      columns X (Nat.log2 X) - exactly 4 X ≤
        (Nat.log2 X-1)*(1+2*(Nat.log2 X)^D) := by
  obtain ⟨D,B,h⟩ := full_sparse.mp hs
  refine ⟨max D B,fun X => ?_⟩
  have he : excess X ≤ (Nat.log2 X-1)*(Nat.log2 X)^(max D B) := by
    simpa only [budget, Nat.zero_max] using h.global.excess_bound X
  have h₃ := three_bound X
  have h₅ := five_le_excess X
  refine ⟨h₅.trans he,(mass_bound X).trans (Nat.mul_le_mul_left _ he),?_,?_⟩
  · rw [column_difference, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add h₃ he
  · rw [← total_columns, total_four, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm _ 2]
    omega

end Singmaster.Frequencies
