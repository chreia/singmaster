module

public import Pascal.Collapse.Intervals

/-!
# The two actual products on the graph

The leading generator is the first falling factorial. The graph error
is the cross-product difference. Both are polynomials in the original
eight variables before any formal row increment.
-/

@[expose] public section
noncomputable section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Singmaster.Products MvPolynomial Slot

variable {p M A B c : ℕ} {K : Type} [CommRing K]

theorem Height.interval {u : Jet K} (h : Height p M 1 u) (d : ℕ) :
    Height p M d (P d u) := by
  induction d with
  | zero => simpa [P] using Height.const p M (1 : K)
  | succ d ih =>
    rw [interval_succ]
    apply ih.mul
    apply h.sub
    simpa using (Height.const p M (d : K)).mono (Nat.zero_le 1)

variable [Fact p.Prime] [CharP K p]

def frame (p M A B c : ℕ) [Fact p.Prime] [CharP K p] : Frame p M K where
  G := P M (xW p)
  E := uW p * second A B c (xW p) (yW p) - vW p * P M (xW p)

theorem frame_lo (p M A B c : ℕ) [Fact p.Prime] [CharP K p] :
    (frame (K := K) p M A B c).G.lo = P M ((xW p).lo) :=
  map_P W.base M (xW p)

theorem frame_pow (p M A B c : ℕ) [Fact p.Prime] [CharP K p] :
    (frame (K := K) p M A B c).G.lo ^ p = q₁ p M := by
  rw [frame_lo]
  exact map_P (frobenius (Jet K) p) M (xW p).lo

theorem frame_error {R : Type} [CommRing R] [CharP R p] {ψ : Jet K →+* R}
    (h : OnGraph p M A B c ψ) :
    ψ (frame p M A B c).E.hi = 0 ∧ ψ (frame p M A B c).E.lo ^ p = 0 := by
  have he : Small (W.map ψ (frame p M A B c).E) := by
    simp only [frame, map_sub, map_mul, map_P, map_second]
    exact h
  exact ⟨he.2,he.1⟩

variable [Nontrivial K]

theorem frame_major_cost (p M A B c : ℕ) [Fact p.Prime] [CharP K p] :
    Height p M M (frame (K := K) p M A B c).G.lo := by
  rw [frame_lo]
  exact (Height.var p M (.inl x)).interval M

theorem frame_error_cost (hM : A+B=M) :
    Height p M (2*M) (frame (K := K) p M A B c).E.lo := by
  have hb (Z : W p (Jet K)) : Z.lo = W.base Z := rfl
  rw [hb]
  simp only [frame,map_sub,map_mul,map_P,map_second,two_mul]
  have hx : Height p M 1 (W.base (xW p) : Jet K) := Height.var p M (.inl x)
  have hy : Height p M 1 (W.base (yW p) : Jet K) := Height.var p M (.inl y)
  have hc : Height p M 1 (c : Jet K) := by
    simpa using (Height.const p M (c : K)).mono (Nat.zero_le 1)
  have hq := ((hy.sub hc).interval A).mul ((hy.sub hx).interval B)
  rw [hM] at hq
  exact ((Height.var p M (.inr x)).mul hq).sub ((Height.var p M (.inr y)).mul (hx.interval M))

def rowChangeX (p : ℕ) [Fact p.Prime] [CharP K p] : Change p K :=
  W.map C (xW p) + rowX p

def rowChangeY (p : ℕ) [Fact p.Prime] [CharP K p] : Change p K :=
  W.map C (yW p) + rowY p

namespace Frame

variable (D : Frame p M K)

theorem x_size : Size D 1 (W.map C (xW p)) :=
  Size.var D (.inl x) (.inl z) le_rfl (Nat.mul_le_mul_left p (Nat.le_add_left M 1))

theorem y_size : Size D 1 (W.map C (yW p)) :=
  Size.var D (.inl y) (.inl w) le_rfl (Nat.mul_le_mul_left p (Nat.le_add_left M 1))

theorem u_size : Size D M (W.map C (uW p)) :=
  Size.var D (.inr x) (.inr z) le_rfl (Nat.mul_le_mul_left p (Nat.le_add_left M M))

theorem v_size : Size D M (W.map C (vW p)) :=
  Size.var D (.inr y) (.inr w) le_rfl (Nat.mul_le_mul_left p (Nat.le_add_left M M))

theorem x_change : Size D 1 (rowChangeX p) :=
  D.x_size.add ((Size.inc D x z).mono (Nat.zero_le _))

theorem y_change : Size D 1 (rowChangeY p) :=
  D.y_size.add ((Size.inc D y w).mono (Nat.zero_le _))

omit [Nontrivial K] in
theorem x_delta : Adapted D 1 (rowChangeX p - W.map C (xW p)) := by
  rw [rowChangeX, add_sub_cancel_left]
  exact (Adapted.inc D (i := x) (j := z) rfl rfl).mono (Nat.zero_le _)

omit [Nontrivial K] in
theorem y_delta : Adapted D 1 (rowChangeY p - W.map C (yW p)) := by
  rw [rowChangeY, add_sub_cancel_left]
  exact (Adapted.inc D (i := y) (j := w) rfl rfl).mono (Nat.zero_le _)

end Frame

end Singmaster.Collapse

