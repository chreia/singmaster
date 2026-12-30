module

public import Pascal.Collapse.Specialize

/-!
# Distinct root tests for the two enlarged products

The upper variable is translated by the upper slot of the actual Witt
root. The factor vanishing at that root becomes a pure upper power, so
the remaining scalar is the p-th power of a nonzero cofactor.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Products Singmaster.Graph Slot Polynomial

variable {p M A B c l : ℕ} [Fact p.Prime]

private theorem base_P {R : Type*} [CommRing R] [CharP R p] (h : ℕ) (v : W p R) :
    (P h v).lo = P h v.lo := map_P W.base h v

private theorem base_Q {R : Type*} [CommRing R] [CharP R p] (h j : ℕ) (v : W p R) :
    (Q h j v).lo = Q h j v.lo := map_Q W.base h j v

private theorem base_sub {R : Type*} [CommRing R] [CharP R p] (v w : W p R) :
    (v - w).lo = v.lo - w.lo := map_sub W.base v w

private theorem inj_cast (p : ℕ) {i j : ℕ} (hi : i < p) (hj : j < p)
    (e : (i : ZMod p) = j) : i = j := by
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val e

noncomputable def basePoint (p l j : ℕ) [Fact p.Prime] : W p (ZMod p) :=
  j - ((3*l : ℕ) : W p (ZMod p))

theorem basePoint_inj (hp : M+3*l < p) :
    Function.Injective (fun i : Fin (M+3*l) => (basePoint p l i).lo) := by
  intro i j e
  simp only [basePoint, base_sub, W.nat_lo, sub_left_inj] at e
  exact Fin.ext (inj_cast p (i.isLt.trans hp) (j.isLt.trans hp) e)

theorem bigP_ne (p M l : ℕ) [Fact p.Prime] : (bigP (K := ZMod p) p M l).lo ≠ 0 := by
  let φ : Poly (ZMod p) →+* (ZMod p)[X] := MvPolynomial.eval₂Hom C (fun _ => X)
  have he : φ (bigP p M l).lo = P (M+3*l) (X + C ((3*l : ℕ) : ZMod p)) := by
    simp only [bigP, base_P, W.add_lo, W.nat_lo, rowX, map_P, map_add, map_natCast, φ,
      MvPolynomial.eval₂Hom_X']
  have ht := (Top.indeterminate.plus_const (by decide) ((3*l : ℕ) : ZMod p)).falling (M+3*l)
  intro h
  have hh := ht.coeff
  rw [← he, h, map_zero, coeff_zero] at hh
  exact zero_ne_one hh

private theorem map_rowX (D : ℕ) (t : W p (ZMod p)) :
    W.map (site D t) (rowX p) = W.map C t + ⟨0,X^D⟩ := by
  ext <;> simp [rowX, site, point, W.add_hi, carry_right_zero]

private theorem P_pure {R : Type*} [CommRing R] [CharP R p] {h j : ℕ} (hj : j < h) (z : R) :
    P h ((j : W p R) + ⟨0,z⟩) = (⟨0,Q h j (j : R)^p*z⟩ : W p R) := by
  rw [P_split hj, add_sub_cancel_left]
  ext <;> simp [W.mul_hi, base_Q, zero_pow (Fact.out : p.Prime).ne_zero]

private theorem map_bigP {h j : ℕ} (hj : j < M+3*l) :
    W.map (site h (basePoint p l j)) (bigP p M l) =
      ⟨0,C (Q (M+3*l) j (j : ZMod p)^p) * X^h⟩ := by
  rw [bigP, map_P, map_add, map_rowX, basePoint, map_sub, map_natCast, map_natCast,
    map_natCast, add_right_comm, sub_add_cancel, P_pure hj]
  rw [map_pow, map_Q, map_natCast]

private theorem other_top (hM : A+B=M) (t : W p (ZMod p)) (D c l : ℕ) :
    Top (site D t (bigQ p A B c l).lo) (M+3*l) 1 := by
  have shift (a : ZMod p) (n : ℕ) :
      Top (P n (X - C a + C (l : ZMod p))) n 1 :=
    ((Top.indeterminate.sub_const (by decide) a).plus_const (by decide) _).falling _
  have hprod := (shift c (A+l)).times (shift t.lo (B+2*l))
  rw [show A+l+(B+2*l) = M+3*l by omega, one_mul] at hprod
  simp only [bigQ, W.mul_lo, base_P, W.add_lo, base_sub, W.nat_lo, rowX, rowY, map_P, map_mul,
    map_sub, map_add, map_natCast, site, MvPolynomial.eval₂Hom_X', point] at hprod ⊢
  exact hprod

theorem root_tests (hM : A+B=M) (hp : M+3*l < p) (i : Fin (M+3*l)) :
    ∃ u, Good (M+3*l) (bigP p M l) (bigQ p A B c l) (basePoint p l i) u := by
  let D := gap p (M+3*l)
  have he := map_bigP (p := p) (h := D) i.isLt
  have hz := congrArg W.lo he
  have hu := congrArg W.hi he
  rw [W.map_lo] at hz
  rw [W.map_hi] at hu
  refine ⟨Q (M+3*l) i (i.val : ZMod p)^p,hz,?_,?_,other_top hM _ _ _ _⟩
  · rw [hu]
    simpa only [zero_add, mul_one] using
      (Top.const (Q (M+3*l) i (i.val : ZMod p)^p)).times (Top.variable_pow D)
  · exact pow_ne_zero _ (Q_root_ne_zero i.isLt fun _ ha _ hb => inj_cast p (ha.trans hp) (hb.trans hp))

end Singmaster.Collapse
