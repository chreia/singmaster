module

public import Pascal.Collapse.Adaptation
public import Pascal.Graph.Shifts

/-!
# Evaluating a shifted scalar polynomial at the formal increments

Each coefficient in this expansion is the corresponding invariant
coefficient, translated in the two original rows.
-/

@[expose] public section
noncomputable section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Singmaster.Products MvPolynomial Slot

variable {p M A B c l s t : ℕ} {K : Type} [CommRing K] [Fact p.Prime] [CharP K p]

def push (p s t : ℕ) [Fact p.Prime] [CharP K p] : Poly K →+* Poly (Jet K) :=
  atRows (C.comp C) (rowChangeX p - (s : Change p K)) (rowChangeY p - (t : Change p K))

theorem push_const (u : K) : push p s t (C u) = C (C u) := by
  rw [push, atRows, eval₂Hom_C]; rfl

theorem push_x : push (K := K) p s t (X x) = (rowChangeX p - (s : Change p K)).lo := by
  rw [push, atRows, eval₂Hom_X']; rfl

theorem push_y : push (K := K) p s t (X y) = (rowChangeY p - (t : Change p K)).lo := by
  rw [push, atRows, eval₂Hom_X']; rfl

theorem push_z : push (K := K) p s t (X z) = (rowChangeX p - (s : Change p K)).hi := by
  rw [push, atRows, eval₂Hom_X']; rfl

theorem push_w : push (K := K) p s t (X w) = (rowChangeY p - (t : Change p K)).hi := by
  rw [push, atRows, eval₂Hom_X']; rfl

theorem push_first : W.map (push (K := K) p s t) (bigP p M l) = largeX p M l s := by
  have hx : W.map (push (K := K) p s t) (rowX p) = rowChangeX p - (s : Change p K) :=
    W.ext push_x push_z
  rw [bigP,map_P,map_add,map_natCast,hx]
  rfl

theorem push_second : W.map (push (K := K) p s t) (bigQ p A B c l) = largeY p A B c l s t := by
  have hx : W.map (push (K := K) p s t) (rowX p) = rowChangeX p - (s : Change p K) :=
    W.ext push_x push_z
  have hy : W.map (push (K := K) p s t) (rowY p) = rowChangeY p - (t : Change p K) :=
    W.ext push_y push_w
  simp only [bigQ,largeY,map_mul,map_P,map_add,map_sub,map_natCast,hx,hy]

theorem push_det : push (K := K) p s t (det (bigP p M l) (bigQ p A B c l)) =
    det (largeX p M l s) (largeY p A B c l s t) := by
  rw [← push_first (t := t), ← push_second]
  simp only [det, W.map_lo, W.map_hi, map_mul, map_sub, map_pow]

theorem push_eq :
    push (K := K) p s t =
      expandAt p C (rows (xW p - (s : W p (Jet K))) (yW p - (t : W p (Jet K)))) := by
  have hx : (X : Point (Poly (Jet K))) = rows (rowX p) (rowY p) := by
    funext i; cases i <;> rfl
  rw [push, atRows, expandAt, hx, map_rows, ← rows_add, map_sub, map_sub,
    map_natCast, map_natCast, sub_add_eq_add_sub, sub_add_eq_add_sub]
  rfl

theorem push_value (F : Poly K) (r : Exponent) :
    (push p s t F).coeff r =
      atRows C (xW p - (s : W p (Jet K))) (yW p - (t : W p (Jet K)))
        (invariantCoeff p r F) := by
  let U := xW p - (s : W p (Jet K))
  let V := yW p - (t : W p (Jet K))
  have hc : (atRows C U V).comp (C : K →+* Poly K) = C := by
    ext a; simp [atRows]
  have hx : (atRows (K := K) C U V ∘ X) = rows U V := by
    funext i; simp [atRows]
  rw [push_eq, invariantCoeff, map_expand, hc, hx]

theorem push_coeff (F : Poly (ZMod p)) (r : Exponent) (b : ℕ × ℕ) :
    (push p b.1 b.2 F).coeff r =
      rename Sum.inl (translate p (backward p b) (invariantCoeff p r F)) := by
  rw [push_value, ← atRows_eq_rename p, atRows, atRows, eval_translate, backward,
    map_rows, map_neg, map_neg, map_natCast, map_natCast, ← rows_add, neg_add_eq_sub,
    neg_add_eq_sub]

end Singmaster.Collapse

