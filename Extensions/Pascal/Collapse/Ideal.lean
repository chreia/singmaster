module

public import Pascal.Collapse.Size

/-!
# Determinants in a filtered Witt ideal

The first row G generates the leading terms of each adapted pair. For
such a pair the p-th power of the base and the upper slot have the same
leading multiplier. The alternating determinant cancels both leading terms.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Singmaster.Products MvPolynomial Slot

variable {p M k l : ℕ} {K : Type} [CommRing K]

structure Witness (A : Frame p M K) (k : ℕ) (Z : Change p K) (r : Poly (Jet K)) : Prop where
  size : Cut A 0 (p*k) r
  base : Cut A 1 k Z.lo
  low : Cut A (2*p) (p*k) (Z.lo^p - C A.G.lo^p * r)
  high : Cut A p (p*(k+M)) (Z.hi - C A.G.hi * r)

def Adapted (A : Frame p M K) (k : ℕ) (Z : Change p K) : Prop :=
  ∃ r, Witness A k Z r

namespace Adapted

variable {A : Frame p M K} {Z R : Change p K}

theorem base (hz : Adapted A k Z) : Cut A 1 k Z.lo := hz.choose_spec.base

theorem mono (hz : Adapted A k Z) (hk : k ≤ l) : Adapted A l Z := by
  obtain ⟨r,h⟩ := hz
  exact ⟨r,h.size.mono le_rfl (Nat.mul_le_mul_left _ hk),h.base.mono le_rfl hk,
    h.low.mono le_rfl (Nat.mul_le_mul_left _ hk),
    h.high.mono le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk _))⟩

theorem mul (hz : Adapted A k Z) (hr : Size A l R) : Adapted A (k+l) (Z*R) := by
  obtain ⟨r,h⟩ := hz
  refine ⟨r*R.lo^p, ?_, ?_, ?_, ?_⟩
  · exact (h.size.mul (hr.lo.pow p)).mono (Nat.zero_le _) (Nat.mul_add p k l).symm.le
  · exact h.base.mul hr.lo
  · rw [W.mul_lo, mul_pow, ← mul_assoc, ← sub_mul]
    exact (h.low.mul (hr.lo.pow p)).mono (Nat.le_add_right _ _) (Nat.mul_add p k l).symm.le
  · rw [W.mul_hi, show Z.lo^p*R.hi + R.lo^p*Z.hi - C A.G.hi*(r*R.lo^p) =
        Z.lo^p*R.hi + (Z.hi-C A.G.hi*r)*R.lo^p by ring]
    apply Cut.add
    · refine ((h.base.pow p).mul hr.hi).mono (by simp) ?_
      rw [← Nat.mul_add, ← Nat.add_assoc]
    · refine (h.high.mul (hr.lo.pow p)).mono (Nat.le_add_right _ _) ?_
      rw [← Nat.mul_add, Nat.add_right_comm k]

variable [Fact p.Prime] [CharP K p]

theorem add (hz : Adapted A k Z) (hr : Adapted A k R) : Adapted A k (Z+R) := by
  obtain ⟨r,h⟩ := hz
  obtain ⟨s,g⟩ := hr
  refine ⟨r+s,h.size.add g.size,h.base.add g.base,?_,?_⟩
  · rw [W.add_lo, add_pow_char, mul_add, add_sub_add_comm]
    exact h.low.add g.low
  · rw [W.add_hi, mul_add (C A.G.hi), add_sub_right_comm, add_sub_add_comm]
    exact (h.high.add g.high).add ((h.base.carrying g.base).mono
      (by simp) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

theorem neg (hz : Adapted A k Z) : Adapted A k (-Z) := by
  have h : Size A 0 (-1 : Change p K) := by
    simpa using (Size.cst (k := 0) A 1).neg
  simpa using hz.mul h

theorem sub (hz : Adapted A k Z) (hr : Adapted A k R) : Adapted A k (Z-R) := by
  rw [sub_eq_add_neg]
  exact hz.add hr.neg

omit [CharP K p] in
theorem zero (A : Frame p M K) (k : ℕ) : Adapted A k 0 := by
  refine ⟨0,Cut.zero _ _ _,Cut.zero _ _ _,?_,?_⟩
  · rw [W.zero_lo, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
    exact Cut.zero _ _ _
  · rw [W.zero_hi, mul_zero,sub_zero]
    exact Cut.zero _ _ _

theorem major (A : Frame p M K) : Adapted A M (W.map C A.G) := by
  refine ⟨1,(Cut.one A).mono le_rfl (Nat.zero_le _), Cut.major A,?_,?_⟩
  · rw [W.map_lo, mul_one, sub_self]
    exact Cut.zero _ _ _
  · rw [W.map_hi, mul_one, sub_self]
    exact Cut.zero _ _ _

theorem error (A : Frame p M K) : Adapted A (2*M) (W.map C A.E) := by
  refine ⟨0,Cut.zero _ _ _, Cut.error A, ?_, ?_⟩
  · rw [W.map_lo, mul_zero, sub_zero]
    exact Cut.error_pow _ _ _
  · rw [W.map_hi, mul_zero, sub_zero]
    exact Cut.error_hi _ _ _

omit [Fact p.Prime] [CharP K p] in
theorem inc (A : Frame p M K) {i j : Slot} (hi : slotWeight p i = 1)
    (hj : slotWeight p j = p) : Adapted A 0 ⟨X i,X j⟩ := by
  have hx := Cut.var A i
  have hy := Cut.var A j
  rw [hi, Nat.mul_one] at hx
  rw [hj] at hy
  refine ⟨0,Cut.zero _ _ _,hx.mono (by decide) le_rfl, ?_, ?_⟩
  · rw [mul_zero (C A.G.lo ^ p), sub_zero]
    exact (hx.pow p).mono (Nat.mul_comm _ _).le le_rfl
  · rw [mul_zero, sub_zero]
    exact hy.mono (by omega) (Nat.zero_le _)


omit [Fact p.Prime] [CharP K p] in
theorem determinant {Z R : Change p K} {A : Frame p M K} (hz : Adapted A k Z)
    (hr : Adapted A l R) (hg : Cut A 0 (p*(M+M)) (C A.G.hi)) :
    Cut A (2*p) (p*(k+l+2*M)) (det Z R) := by
  obtain ⟨r,h⟩ := hz
  obtain ⟨s,g⟩ := hr
  rw [show det Z R =
    (Z.lo^p*(R.hi-C A.G.hi*s)-R.lo^p*(Z.hi-C A.G.hi*r)) +
    ((Z.lo^p-C A.G.lo^p*r)*C A.G.hi*s-(R.lo^p-C A.G.lo^p*s)*C A.G.hi*r)
      by unfold det; ring]
  refine Cut.add (Cut.sub ?_ ?_) (Cut.sub ?_ ?_)
  · refine ((h.base.pow p).mul g.high).mono (by omega) ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  · refine ((g.base.pow p).mul h.high).mono (by omega) ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  · refine ((h.low.mul hg).mul g.size).mono (by omega) ?_
    exact (show p*k+p*(M+M)+p*l = p*(k+l+2*M) by ring).le
  · refine ((g.low.mul hg).mul h.size).mono (by omega) ?_
    exact (show p*l+p*(M+M)+p*k = p*(k+l+2*M) by ring).le

end Adapted

theorem det_scale {R : Type*} [CommRing R] (V Z R' : W p R) :
    det (V*Z) (V*R') = V.lo^(2*p)*det Z R' := by
  simp only [det, W.mul_lo, W.mul_hi, mul_pow, two_mul, pow_add]
  ring

end Singmaster.Collapse

