module

public import Pascal.Collapse.Rows

/-!
# Adapted pairs for all short negative shifts

Both row products, after multiplying by the first quotient, belong to
the filtered Witt ideal. The argument applies unchanged where roots of
the two factors in the second row coincide.
-/

@[expose] public section
noncomputable section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Singmaster.Products MvPolynomial Slot

variable {p M A B c l s t : ℕ} {K : Type} [CommRing K] [Nontrivial K]
  [Fact p.Prime] [CharP K p]

theorem major_upper (p M A B c : ℕ) [Fact p.Prime] [CharP K p] :
    Cut (frame (K := K) p M A B c) 0 (p*(M+M)) (C (frame p M A B c).G.hi) := by
  let D : Frame p M K := frame p M A B c
  have h : Size D M (W.map C D.G) := by
    simp only [D, frame, map_P]
    exact D.x_size.interval M
  exact h.hi

theorem adapted_first (p M A B c : ℕ) [Fact p.Prime] [CharP K p] :
    Adapted (frame (K := K) p M A B c) (M+M) (W.map C (uW p) * P M (rowChangeX p)) := by
  let D : Frame p M K := frame p M A B c
  have h₀ : Adapted D (M+M) (P M (W.map C (xW p)) * W.map C (uW p)) := by
    rw [← map_P]
    exact (Adapted.major D).mul D.u_size
  have h₁ := (D.x_delta.interval_difference D.x_change D.x_size M).mul D.u_size
  rw [mul_comm]
  simpa only [sub_mul, sub_add_cancel] using h₁.add h₀

theorem second_change (D : Frame p M K) (A B c : ℕ) :
    Adapted D (A+B) (second A B c (rowChangeX p) (rowChangeY p) -
      second A B c (W.map C (xW p)) (W.map C (yW p))) := by
  have ha := D.y_change.sub (Size.cst _ c)
  have hb := D.y_size.sub (Size.cst _ c)
  have hc := D.y_change.sub D.x_change
  have hd := D.y_size.sub D.x_size
  unfold second
  apply Adapted.product_difference (ha.interval A) (hd.interval B)
  · apply Adapted.interval_difference ha hb
    rw [sub_sub_sub_cancel_right]
    exact D.y_delta
  · apply Adapted.interval_difference hc hd
    rw [sub_sub_sub_comm]
    exact D.y_delta.sub D.x_delta

theorem adapted_second (hM : A+B=M) :
    Adapted (frame (K := K) p M A B c) (M+(A+B))
      (W.map C (uW p) * second A B c (rowChangeX p) (rowChangeY p)) := by
  let D : Frame p M K := frame p M A B c
  have h₀ : Adapted D (M+M)
      (W.map C (uW p) * second A B c (W.map C (xW p)) (W.map C (yW p))) := by
    have hε := Adapted.error D
    rw [two_mul] at hε
    have hg := (Adapted.major D).mul D.v_size
    rw [mul_comm] at hg
    have h := hε.add hg
    simp only [D, frame, map_sub, map_mul, map_P, map_second, sub_add_cancel] at h
    exact h
  have h₁ := (second_change D A B c).mul D.u_size
  rw [hM, mul_comm] at h₁
  rw [hM]
  simpa only [mul_sub, sub_add_cancel] using h₁.add h₀

def largeX (p M l s : ℕ) [Fact p.Prime] [CharP K p] : Change p K :=
  P (M+3*l) (rowChangeX p - (s : Change p K) + ((3*l : ℕ) : Change p K))

def largeY (p A B c l s t : ℕ) [Fact p.Prime] [CharP K p] : Change p K :=
  P (A+l) (rowChangeY p - (t : Change p K) - (c : Change p K) + (l : Change p K)) *
    P (B+2*l) (rowChangeY p - (t : Change p K) - (rowChangeX p - (s : Change p K)) + (l : Change p K))

theorem largeX_adapted (hs : s ≤ l) :
    Adapted (frame (K := K) p M A B c) (M+(M+3*l))
      (W.map C (uW p) * largeX p M l s) := by
  let D : Frame p M K := frame p M A B c
  have h := Adapted.enlarge_first D.x_change (adapted_first p M A B c)
    (show 3*l-s ≤ 3*l by omega)
  rw [Nat.cast_sub (by omega),
    show rowChangeX p + (((3*l : ℕ) : Change p K) - (s : Change p K)) =
      rowChangeX p - (s : Change p K) + ((3*l : ℕ) : Change p K) by ring] at h
  exact h

theorem largeY_adapted (hM : A+B=M) (hs : s ≤ l) (ht : t ≤ l) :
    Adapted (frame (K := K) p M A B c) (M+(M+3*l))
      (W.map C (uW p) * largeY p A B c l s t) := by
  let D : Frame p M K := frame p M A B c
  have ha := D.y_change.sub (Size.cst _ c)
  have hb := D.y_change.sub D.x_change
  have h := Adapted.enlarge_second ha hb
    (adapted_second (K := K) (p := p) (c := c) hM)
    (show l-t ≤ l by omega) (show l+s-t ≤ 2*l by omega)
  rw [Nat.cast_sub ht, Nat.cast_sub (show t ≤ l+s by omega), Nat.cast_add,
    show (A+l)+(B+2*l)=M+3*l by omega] at h
  have h₁ (x y z w : Change p K) : x-y+(z-w) = x-w-y+z := by ring
  have h₂ (x y z w v : Change p K) : x-y+(z+w-v) = x-v-(y-w)+z := by ring
  rw [h₂, h₁] at h
  exact h

theorem Frame.largeX_size (D : Frame p M K) (l s : ℕ) :
    Size D (M+3*l) (largeX p M l s) :=
  ((D.x_change.sub (Size.cst _ _)).add (Size.cst _ _)).interval _

theorem Frame.largeY_size (D : Frame p M K) (c l s t : ℕ) (hM : A+B=M) :
    Size D (M+3*l) (largeY p A B c l s t) := by
  rw [show M+3*l=(A+l)+(B+2*l) by omega]
  exact ((((D.y_change.sub (Size.cst _ _)).sub (Size.cst _ _)).add
    (Size.cst _ _)).interval _).mul
      ((((D.y_change.sub (Size.cst _ _)).sub (D.x_change.sub (Size.cst _ _))).add
        (Size.cst _ _)).interval _)

end Singmaster.Collapse

