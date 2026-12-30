module

public import Pascal.Packet.Ray

/-!
# Changes along elementary directions

For the lower bound only the order of the base matters. The positive
coordinate of the elementary increment may be any polynomial at all.
-/

@[expose] public section

namespace Singmaster.Packet

open Coord Singmaster.Graph MvPolynomial
open Singmaster.Contact (carry)

variable {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem upper_var (s : Coord) (a : ℕ) :
    Ray true 0 a (X s : Family K) :=
  (Ray.var true 0 s).mono (Nat.zero_le _)

private theorem upper_slots (a b : Polynomial K)
    (ha : Ray true 0 1 (C a)) (hb : Ray true 0 1 (C b)) (s : Coord) :
    Ray true 0 (total p s) (left (⟨W.teich p a,W.teich p b,0⟩ : Upper p _) s) := by
  cases s with
  | x => exact ha.plus (upper_var x 1)
  | y => exact hb.plus (upper_var y 1)
  | z =>
    have h := ha.times (upper_var (K := K) y 0)
    simpa only [left, coords, slots, Upper.mul_z, Upper.map_z, map_zero, zero_add,
      W.add_lo, W.mul_lo, Upper.map_x, W.map_lo, W.teich, unpack, total] using
      (upper_var z 1).plus h
  | u =>
    simpa only [left, coords, slots, Upper.mul_x, W.add_hi, Upper.map_x,
      W.map_hi, W.map_lo, W.teich, map_zero, zero_add, unpack, total] using
      (upper_var u p).plus (ha.carry_bound (upper_var x 1) p)
  | v =>
    simpa only [left, coords, slots, Upper.mul_y, W.add_hi, Upper.map_y,
      W.map_hi, W.map_lo, W.teich, map_zero, zero_add, unpack, total] using
      (upper_var v p).plus (hb.carry_bound (upper_var y 1) p)
  | w =>
    have hy : Ray true 0 1 (C a * X y) := ha.times (upper_var y 0)
    have hv : Ray true 0 p (C a ^ p * X v) := by
      simpa only [Nat.one_mul,Nat.add_zero] using (ha.power p).times (upper_var v 0)
    simpa only [left, coords, slots, Upper.mul_z, Upper.map_z, map_zero, zero_add,
      W.add_lo, W.mul_lo, W.add_hi, W.mul_hi, Upper.map_x, W.map_lo, W.map_hi, W.teich,
      mul_zero, add_zero, unpack, total] using
      ((upper_var w p).plus hv).plus ((upper_var z 1).carry_bound hy p)

theorem axis_degree (i : Bool) (j : Exp) (k : Exp) :
    ((pull (Upper.axis i (W.teich p Polynomial.X)) (monomial j 1) : Family K).coeff k).natDegree
      ≤ weight (total p) j := by
  have h (s : Coord) :
      Ray true 0 (total p s) (left (Upper.axis i (W.teich p Polynomial.X)) s : Family K) := by
    cases i with
    | false => exact upper_slots _ 0 (Ray.parameter _ _) (by rw [map_zero]; exact Ray.zero _ _ _) s
    | true => exact upper_slots 0 _ (by rw [map_zero]; exact Ray.zero _ _ _) (Ray.parameter _ _) s
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  by_contra he
  have hw := Ray.monomial_one h j k n he
  simp [Test,weight] at hw
  exact hn.not_ge hw

private theorem lower_slots (a b : W p (Polynomial K))
    (ha : Ray false (early p) 1 (C a.lo)) (hb : Ray false (early p) 1 (C b.lo)) (s : Coord) :
    Ray false (early p) (early p s) (left (⟨a,b,0⟩ : Upper p _) s) := by
  have h (t : Coord) := Ray.var (K := K) false (early p) t
  cases s with
  | x => exact ha.plus (h x)
  | y => exact hb.plus (h y)
  | z =>
    have ht := ha.times (Ray.low_zero (early p) (X y))
    simpa only [left, coords, slots, Upper.mul_z, Upper.map_z, map_zero, zero_add,
      W.add_lo, W.mul_lo, Upper.map_x, W.map_lo, unpack, early] using (h z).plus ht
  | u | v => exact Ray.low_zero _ _
  | w =>
    have hy : Ray false (early p) 1 (C a.lo * X y) :=
      ha.times (Ray.low_zero _ _)
    have hv : Ray false (early p) p (C a.lo ^ p * X v) := by
      simpa only [Nat.one_mul,Nat.add_zero] using (ha.power p).times (Ray.low_zero _ (X v))
    have hy' : Ray false (early p) p (X y ^ p * C a.hi) := by
      have h' : Ray false (early p) 1 (X y : Family K) := h y
      simpa only [Nat.one_mul,Nat.add_zero] using (h'.power p).times (Ray.low_zero _ (C a.hi))
    simpa only [left, coords, slots, Upper.mul_z, Upper.map_z, map_zero, zero_add,
      W.add_lo, W.mul_lo, W.add_hi, W.mul_hi, Upper.map_x, W.map_lo, W.map_hi,
      unpack, early] using
      ((h w).plus (hv.plus hy')).plus ((h z).carry_bound hy p)

theorem axis_lower (i : Bool) (a : W p (Polynomial K))
    (ha : Ray false (early p) 1 (C a.lo)) (j k : Exp) (n : ℕ)
    (hn : ((pull (Upper.axis i a) (monomial j 1)).coeff k).coeff n ≠ 0) :
    weight (early p) j ≤ weight (early p) k + n := by
  have h (s : Coord) :
      Ray false (early p) (early p s) (left (Upper.axis i a) s) := by
    cases i with
    | false =>
      exact lower_slots a 0 ha (by rw [W.zero_lo,map_zero]; exact Ray.zero _ _ _) s
    | true =>
      exact lower_slots 0 a (by rw [W.zero_lo,map_zero]; exact Ray.zero _ _ _) ha s
  exact Ray.monomial_one h j k n hn

end Singmaster.Packet

