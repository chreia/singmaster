module

public import Pascal.Graph.Witt
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Jet congruence for the two-slot graph

If J^p = 0, the Witt pairs with base in J and positive coordinate zero
form an ideal. Equality of the two products at a center therefore persists
modulo this ideal after independent base increments in J.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Singmaster.Products

variable {p m n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def rows (a b : W p R) : Point R := point a.lo b.lo a.hi b.hi

theorem rows_add (a b c d : W p R) :
    rows (a+c) (b+d) = Contact.add p (rows a b) (rows c d) := rfl

def Small (a : W p R) : Prop := a.lo^p = 0 ∧ a.hi = 0

variable [Fact p.Prime] [CharP R p]

theorem map_rows [CharP S p] (φ : R →+* S) (a b : W p R) :
    φ ∘ rows a b = rows (W.map φ a) (W.map φ b) := by
  funext i
  cases i <;> rfl

omit [Fact p.Prime] [CharP R p] in
theorem Small.mul_left {a : W p R} (ha : Small a) (b : W p R) : Small (b*a) := by
  constructor
  · rw [W.mul_lo, mul_pow, ha.1, mul_zero]
  · rw [W.mul_hi, ha.1, ha.2, mul_zero, zero_mul, add_zero]

theorem Small.mul_right {a : W p R} (ha : Small a) (b : W p R) : Small (a*b) := by
  rw [mul_comm]
  exact ha.mul_left b

theorem Small.frobenius {a b : W p R} (h : Small (a-b)) : a.lo^p = b.lo^p := by
  apply sub_eq_zero.mp
  rw [← sub_pow_char]
  have he : (a-b).lo = a.lo-b.lo := map_sub W.base a b
  exact he ▸ h.1

theorem Small.graph {g w a b : W p R} (h : Small (b*w-g*a)) :
    Small (W.teich p (b.lo^2)*w - g*(a*b.adj)) := by
  rw [← b.adj_identity,
    show b*b.adj*w - g*(a*b.adj) = (b*w-g*a)*b.adj by ring]
  exact h.mul_right _

omit [Fact p.Prime] [CharP R p] in
theorem nil_power {J : Ideal R} (hJ : J^p = ⊥) {a : R} (ha : a ∈ J) : a^p = 0 := by
  have he := Ideal.pow_mem_pow ha p
  rwa [hJ, Ideal.mem_bot] at he

omit [Fact p.Prime] [CharP R p] in
theorem nil_carry {J : Ideal R} (hJ : J^p = ⊥) {a b : R} (ha : a ∈ J) (hb : b ∈ J) :
    carry p a b = 0 := by
  rw [carry, Finset.sum_eq_zero, neg_zero]
  intro i hi
  have hip : i ≤ p := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  have he := Ideal.mul_mem_mul (Ideal.pow_mem_pow ha i) (Ideal.pow_mem_pow hb (p-i))
  rw [← pow_add, Nat.add_sub_of_le hip, hJ, Ideal.mem_bot] at he
  rw [he, zero_mul]

def jetIdeal (J : Ideal R) (hJ : J^p = ⊥) : Ideal (W p R) where
  carrier := {a | a.lo ∈ J ∧ a.hi = 0}
  zero_mem' := ⟨J.zero_mem, rfl⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨J.add_mem ha hb, ?_⟩
    rw [W.add_hi, ha', hb', nil_carry hJ ha hb, zero_add, zero_add]
  smul_mem' := by
    rintro b a ⟨ha, ha'⟩
    exact ⟨J.mul_mem_left b.lo ha, (Small.mul_left (a := a) ⟨nil_power hJ ha, ha'⟩ b).2⟩

theorem small_mem {J : Ideal R} (hJ : J^p = ⊥) {a : W p R}
    (ha : a ∈ jetIdeal J hJ) : Small a :=
  ⟨nil_power hJ ha.1, ha.2⟩

theorem graph_center {J : Ideal R} (hJ : J^p = ⊥)
    {x y u v X Y U V : W p R} (he : u * P n y = v * P m x)
    (hx : X-x ∈ jetIdeal J hJ) (hy : Y-y ∈ jetIdeal J hJ)
    (hu : U-u ∈ jetIdeal J hJ) (hv : V-v ∈ jetIdeal J hJ) :
    Small (U * P n Y - V * P m X) := by
  let f := Ideal.Quotient.mk (jetIdeal J hJ)
  have hp : f U * P n (f Y) = f V * P m (f X) := by
    rw [Ideal.Quotient.eq.mpr hu, Ideal.Quotient.eq.mpr hv, Ideal.Quotient.eq.mpr hx,
      Ideal.Quotient.eq.mpr hy, ← map_P f, ← map_P f, ← map_mul, ← map_mul, he]
  apply small_mem hJ
  apply Ideal.Quotient.eq.mp
  simpa only [map_mul, map_P] using hp

theorem split_graph {j k : ℕ} (hj : j < m) (hk : k < n) (x y u v : W p R)
    (h : Small (u * P n y - v * P m x)) :
    Small ((u * Q n k y) * (y-(k : W p R)) - (x-(j : W p R)) * (v * Q m j x)) := by
  rw [P_split hj, P_split hk] at h
  rwa [show u * Q n k y * (y-(k : W p R)) = u * ((y-(k : W p R))* Q n k y) by ac_rfl,
    show (x-(j : W p R))*(v * Q m j x) = v * ((x-(j : W p R))*Q m j x) by ac_rfl]

end Singmaster.Graph

