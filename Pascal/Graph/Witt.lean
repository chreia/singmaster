module

public import Pascal.Contact.Derivative
public import Pascal.Products.Roots

/-!
# The two Witt coordinates

A pair carries the length-two operations in characteristic p. A scaled inverse
of a pair with base b multiplies it to the Teichmüller lift of b². All these
operations are polynomial, including at b = 0.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact

/-- A base coordinate and a positive coordinate. -/
@[ext] structure W (p : ℕ) (R : Type*) where
  lo : R
  hi : R

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem carry_right_zero (p : ℕ) (a : R) : carry p a 0 = 0 := by
  rw [carry, Finset.sum_eq_zero, neg_zero]
  intro i hi
  have hip : i < p := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
  rw [zero_pow (Nat.sub_pos_of_lt hip).ne', mul_zero, zero_mul]

theorem carry_left_zero (p : ℕ) (a : R) : carry p 0 a = 0 := by
  rw [carry, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [zero_pow (Finset.mem_erase.mp hi).1, zero_mul, zero_mul]

theorem carry_comm (hp : p.Prime) (a b : R) : carry p a b = carry p b a := by
  have h (x y : Poly ℤ) : carry p x y = carry p y x := by
    apply mul_left_cancel₀ (show (p : Poly ℤ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [carry_ghost hp, carry_ghost hp, add_comm x y, add_comm (x^p) (y^p)]
  let φ : Poly ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (point a b 0 0)
  have he := congrArg φ (h (MvPolynomial.X Slot.x) (MvPolynomial.X Slot.y))
  simpa only [map_carry, φ, MvPolynomial.eval₂Hom_X', point] using he

namespace W

instance : Zero (W p R) := ⟨⟨0, 0⟩⟩
instance : One (W p R) := ⟨⟨1, 0⟩⟩

instance : Add (W p R) where
  add a b := ⟨a.lo+b.lo, a.hi+b.hi+carry p a.lo b.lo⟩

instance : Neg (W p R) where
  neg a := ⟨-a.lo, -a.hi - carry p (-a.lo) a.lo⟩

instance : Mul (W p R) where
  mul a b := ⟨a.lo*b.lo, a.lo^p*b.hi+b.lo^p*a.hi⟩

@[simp] theorem zero_lo : (0 : W p R).lo = 0 := rfl
@[simp] theorem zero_hi : (0 : W p R).hi = 0 := rfl
@[simp] theorem one_lo : (1 : W p R).lo = 1 := rfl
@[simp] theorem one_hi : (1 : W p R).hi = 0 := rfl
@[simp] theorem add_lo (a b : W p R) : (a+b).lo = a.lo+b.lo := rfl
theorem add_hi (a b : W p R) : (a+b).hi = a.hi+b.hi+carry p a.lo b.lo := rfl
@[simp] theorem mul_lo (a b : W p R) : (a*b).lo = a.lo*b.lo := rfl
theorem mul_hi (a b : W p R) : (a*b).hi = a.lo^p*b.hi+b.lo^p*a.hi := rfl
@[simp] theorem neg_lo (a : W p R) : (-a).lo = -a.lo := rfl
theorem neg_hi (a : W p R) : (-a).hi = -a.hi - carry p (-a.lo) a.lo := rfl

variable [Fact p.Prime] [CharP R p]

theorem distributes (a b c : W p R) : a*(b+c) = a*b + a*c := by
  ext
  · simp [mul_add]
  · simp only [mul_hi, add_hi, add_lo, mul_lo, carry_scale, add_pow_char]
    ring

omit [Fact p.Prime] [CharP R p] in
theorem mul_comm_eq (a b : W p R) : a*b = b*a := by
  ext
  · exact mul_comm _ _
  · exact add_comm _ _

instance : CommRing (W p R) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    ext
    · exact add_assoc _ _ _
    · simp only [add_hi, add_lo]
      have h := carry_assoc (Fact.out : p.Prime) a.lo b.lo c.lo
      rw [show a.hi + b.hi + carry p a.lo b.lo + c.hi + carry p (a.lo+b.lo) c.lo =
        a.hi + b.hi + c.hi + (carry p a.lo b.lo + carry p (a.lo+b.lo) c.lo) by ring, h]
      ring
  zero_add a := by ext <;> simp [add_hi, carry_left_zero]
  add_zero a := by ext <;> simp [add_hi, carry_right_zero]
  add_comm a b := by
    ext
    · exact add_comm _ _
    · rw [add_hi, add_hi, carry_comm (Fact.out : p.Prime), add_comm a.hi b.hi]
  neg_add_cancel a := by
    ext
    · simp
    · rw [add_hi, neg_lo, neg_hi, zero_hi]; ring
  left_distrib := distributes
  right_distrib a b c := by rw [mul_comm_eq _ c, distributes, mul_comm_eq c a, mul_comm_eq c b]
  mul_assoc a b c := by
    ext
    · exact mul_assoc _ _ _
    · simp only [mul_hi, mul_lo, mul_pow]; ring
  zero_mul a := by ext <;> simp [mul_hi, zero_pow (Fact.out : p.Prime).ne_zero]
  mul_zero a := by ext <;> simp [mul_hi, zero_pow (Fact.out : p.Prime).ne_zero]
  one_mul a := by ext <;> simp [mul_hi]
  mul_one a := by ext <;> simp [mul_hi]
  mul_comm := mul_comm_eq

def base : W p R →+* R where
  toFun := W.lo
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem nat_lo (j : ℕ) : (j : W p R).lo = (j : R) := map_natCast base j

def map [CharP S p] (φ : R →+* S) : W p R →+* W p S where
  toFun a := ⟨φ a.lo, φ a.hi⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_hi, map_carry]
  map_mul' a b := by ext <;> simp [mul_hi]

@[simp] theorem map_lo [CharP S p] (φ : R →+* S) (a : W p R) :
    (map φ a).lo = φ a.lo := rfl

@[simp] theorem map_hi [CharP S p] (φ : R →+* S) (a : W p R) :
    (map φ a).hi = φ a.hi := rfl

def teich (p : ℕ) (r : R) : W p R := ⟨r, 0⟩

def adj (a : W p R) : W p R := ⟨a.lo, -a.hi⟩

omit [Fact p.Prime] [CharP R p] in
theorem adj_identity (a : W p R) : a * a.adj = teich p (a.lo^2) := by
  ext <;> simp [mul_hi, adj, teich, pow_two]

omit [Fact p.Prime] [CharP R p] in
theorem teich_mul (a : W p R) (r : R) :
    teich p r * a = ⟨r*a.lo, r^p*a.hi⟩ := by
  ext <;> simp [teich, mul_hi]

end W

end Singmaster.Graph
