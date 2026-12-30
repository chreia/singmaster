module

public import Pascal.Collapse.Ideal

/-!
# Incremented and enlarged intervals

A change of arguments by elements of the filtered Witt ideal gives a
difference in the same ideal. Containing a given interval then costs
one unit per additional factor.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Singmaster.Products MvPolynomial Slot

variable {p M k l : ℕ} {K : Type} [CommRing K] [Fact p.Prime] [CharP K p]
  {A : Frame p M K} {Z R Z' R' : Change p K}

theorem Adapted.product_difference (hz : Size A k Z) (hr : Size A l R')
    (h : Adapted A k (Z-Z')) (g : Adapted A l (R-R')) :
    Adapted A (k+l) (Z*R-Z'*R') := by
  rw [show Z*R-Z'*R' = (Z-Z')*R'+(R-R')*Z by ring]
  exact (h.mul hr).add ((g.mul hz).mono (Nat.add_comm _ _).le)

theorem Adapted.interval_difference (hz : Size A 1 Z) (hr : Size A 1 R)
    (h : Adapted A 1 (Z-R)) (d : ℕ) : Adapted A d (P d Z - P d R) := by
  induction d with
  | zero =>
    simp only [P, Finset.range_zero, Finset.prod_empty, sub_self]
    exact Adapted.zero _ _
  | succ d ih =>
    rw [interval_succ,interval_succ]
    exact Adapted.product_difference (hz.interval d) (hr.sub (Size.cst _ _)) ih
      (by rw [sub_sub_sub_cancel_right]; exact h)

theorem cofactor {r : ℕ} (hz : Size A 1 Z) (k : ℕ) (hr : r ≤ l) :
    ∃ F : Change p K, P (k+l) (Z+(r : Change p K)) = P k Z * F ∧ Size A l F := by
  refine ⟨P r (Z+r) * P (l-r) (Z-k),?_,?_⟩
  · rw [show k+l = r+(k+(l-r)) by omega, interval_add, add_sub_cancel_right, interval_add]
    ac_rfl
  · have h := ((hz.add (Size.cst _ r)).interval r).mul
      ((hz.sub (Size.cst _ k)).interval (l-r))
    rwa [Nat.add_sub_of_le hr] at h

theorem Adapted.enlarge_first {V : Change p K} {r : ℕ}
    (hz : Size A 1 Z) (h : Adapted A (M+k) (V*P k Z)) (hr : r ≤ l) :
    Adapted A (M+(k+l)) (V*P (k+l) (Z+(r : Change p K))) := by
  obtain ⟨F,hF,hf⟩ := cofactor hz k hr
  rw [hF,← mul_assoc,← Nat.add_assoc]
  exact h.mul hf

theorem Adapted.enlarge_second {V : Change p K} {a b r s l t : ℕ}
    (hz : Size A 1 Z) (hr : Size A 1 R)
    (h : Adapted A (M+(a+b)) (V * (P a Z * P b R))) (hi : r ≤ l) (hj : s ≤ t) :
    Adapted A (M+((a+l)+(b+t)))
      (V*(P (a+l) (Z+(r : Change p K))*P (b+t) (R+(s : Change p K)))) := by
  obtain ⟨F,hF,hf⟩ := cofactor hz a hi
  obtain ⟨G,hG,hg⟩ := cofactor hr b hj
  rw [hF,hG,
    show V*(P a Z * F * (P b R * G)) = V*(P a Z * P b R)*(F*G) by ac_rfl,
    show M+((a+l)+(b+t)) = M+(a+b)+(l+t) by omega]
  exact h.mul (hf.mul hg)

end Singmaster.Collapse

