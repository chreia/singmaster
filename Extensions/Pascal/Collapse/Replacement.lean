module

public import Pascal.Collapse.Power

/-!
# Replacement of translated invariant coefficients

The replacement is valid in every algebra satisfying the small graph
error condition. Its degree bounds do not depend on the center.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Singmaster.Products MvPolynomial Slot

variable {p M A B c l s t : ℕ} [Fact p.Prime]

theorem images {K : Type} [CommRing K] [Nontrivial K] [CharP K p]
    (hM : A+B=M) (hs : s ≤ l) (ht : t ≤ l) :
    Images (frame (K := K) p M A B c) (M+3*l) (bigP p M l) (bigQ p A B c l)
      (push p s t) (C (uW p).lo) := by
  let D : Frame p M K := frame p M A B c
  have hx := D.x_change.sub (Size.cst _ s)
  have hy := D.y_change.sub (Size.cst _ t)
  have hL := largeX_adapted (K := K) (p := p) (M := M) (A := A) (B := B) (c := c) hs
  have hN := largeY_adapted (K := K) (p := p) (c := c) hM hs ht
  refine ⟨?_,D.u_size.lo,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u
    rw [push_const]
    exact Cut.const _ _
  · rw [← W.map_lo (push p s t), push_first]
    exact hL.base
  · rw [← W.map_lo (push p s t), push_second]
    exact hN.base
  · have h := hL.determinant hN (major_upper p M A B c)
    rw [det_scale, W.map_lo] at h
    rw [push_det]
    exact h
  · rw [push_x]
    exact hx.lo
  · rw [push_y]
    exact hy.lo
  · rw [push_z]
    exact hx.hi
  · rw [push_w]
    exact hy.hi

theorem replacement {f : Poly (ZMod p)} {b : ℕ × ℕ} {r : Exponent}
    (hM : A+B=M) (hl : 10000*l ≤ M) (hm : 1000 ≤ M)
    (hf : Built (M+3*l) (bigP p M l) (bigQ p A B c l) f)
    (hs : b.1 ≤ l) (ht : b.2 ≤ l) (hr : cost (slotWeight p) r ≤ 8*p) :
    Replacement p M A B c (translate p (backward p b) (invariantCoeff p r f)) := by
  have hp := (Fact.out : p.Prime).pos
  have h := (images (p := p) (K := ZMod p) (c := c) hM hs ht).contact hp
    (by omega) (by omega) hf
  obtain ⟨L,hL,he⟩ := h.extract (frame_major_cost p M A B c) (frame_error_cost hM)
    r (382*p) (by omega)
  refine ⟨L,hL.unscale hp (by omega) le_rfl,?_⟩
  intro R _ _ ψ hg
  have hε := frame_error hg
  have h₀ := he ψ hε.1 hε.2
  rw [← map_pow C, coeff_C_mul, push_coeff f r b,
    Nat.mul_comm 7164 p, pow_mul, Nat.mul_comm 382 p, pow_mul, frame_pow] at h₀
  exact h₀

end Singmaster.Collapse

