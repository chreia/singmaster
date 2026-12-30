module

public import Pascal.Collapse.Filtration

/-!
# Costs for shifted Witt products

The upper-coordinate budget includes a single extra allowance for a raw
upper input. Multiplication preserves this allowance.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Singmaster.Products MvPolynomial Slot

variable {p M k l : ℕ} {K : Type} [CommRing K]

abbrev Change (p : ℕ) (K : Type) [CommRing K] := W p (Poly (Jet K))

/-- Size bounds for the two coordinates at any stage of the expansion. -/
structure Size (A : Frame p M K) (k : ℕ) (Z : Change p K) : Prop where
  lo : Cut A 0 k Z.lo
  hi : Cut A 0 (p*(k+M)) Z.hi

namespace Size

variable {A : Frame p M K} {Z R : Change p K}

theorem mono (h : Size A k Z) (hk : k ≤ l) : Size A l Z :=
  ⟨h.lo.mono le_rfl hk, h.hi.mono le_rfl (Nat.mul_le_mul_left p (Nat.add_le_add_right hk M))⟩

theorem add (hz : Size A k Z) (hr : Size A k R) : Size A k (Z+R) := by
  refine ⟨hz.lo.add hr.lo, ?_⟩
  rw [W.add_hi]
  exact (hz.hi.add hr.hi).add ((hz.lo.carrying hr.lo).mono (Nat.zero_le _)
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

theorem neg (hz : Size A k Z) : Size A k (-Z) := by
  refine ⟨hz.lo.neg, ?_⟩
  rw [W.neg_hi]
  exact hz.hi.neg.sub ((hz.lo.neg.carrying hz.lo).mono (Nat.zero_le _)
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

theorem mul (hz : Size A k Z) (hr : Size A l R) : Size A (k+l) (Z*R) := by
  refine ⟨hz.lo.mul hr.lo, ?_⟩
  rw [W.mul_hi]
  apply Cut.add
  · refine ((hz.lo.pow p).mul hr.hi).mono (Nat.zero_le _) ?_
    rw [← Nat.mul_add, ← Nat.add_assoc]
  · refine ((hr.lo.pow p).mul hz.hi).mono (Nat.zero_le _) ?_
    rw [← Nat.mul_add, ← Nat.add_assoc, Nat.add_comm l k]

theorem var (A : Frame p M K) [Nontrivial K] (i j : Increment)
    (hi : price p M i ≤ k) (hj : price p M j ≤ p*(k+M)) :
    Size A k ⟨C (X i),C (X j)⟩ :=
  ⟨Cut.ground A ((Height.var _ _ _).mono hi), Cut.ground A ((Height.var _ _ _).mono hj)⟩

theorem inc (A : Frame p M K) (i j : Slot) : Size A 0 ⟨X i,X j⟩ :=
  ⟨(Cut.var A i).mono (Nat.zero_le _) le_rfl,
   (Cut.var A j).mono (Nat.zero_le _) (Nat.zero_le _)⟩

variable [Fact p.Prime] [CharP K p]

theorem sub (hz : Size A k Z) (hr : Size A k R) : Size A k (Z-R) := by
  rw [sub_eq_add_neg]
  exact hz.add hr.neg

theorem cst (A : Frame p M K) (z : ℕ) : Size A k (z : Change p K) := by
  let f : K →+* Poly (Jet K) := C.comp C
  rw [← map_natCast (W.map f)]
  exact ⟨(Cut.const A _).mono le_rfl (Nat.zero_le _),
    (Cut.const A _).mono le_rfl (Nat.zero_le _)⟩

end Size

theorem interval_succ {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    P (k+1) z = P k z * (z - (k : R)) := by
  rw [P, P, Finset.prod_range_succ]

theorem interval_add {R : Type*} [CommRing R] (a b : ℕ) (z : R) :
    P (a+b) z = P a z * P b (z-(a : R)) := by
  simp only [P, Finset.prod_range_add, Nat.cast_add, sub_sub]

namespace Size

variable {A : Frame p M K} {Z : Change p K} [Fact p.Prime] [CharP K p]

theorem interval (hz : Size A 1 Z) (d : ℕ) : Size A d (P d Z) := by
  induction d with
  | zero =>
    simpa [P] using cst (k := 0) A 1
  | succ d ih =>
    rw [interval_succ]
    exact ih.mul (hz.sub (cst A d))

end Size

end Singmaster.Collapse

