module

public import Pascal.Contact.Support
public import Mathlib.Data.Nat.Choose.Dvd

/-!
# Addition and common multiplication in two Witt slots

The carry is an integral polynomial. Its cocycle identity over the integers
descends by evaluation to every commutative ring. Over characteristic p,
a common multiplier absorbs any increment scaled by the square of its base.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {p : ℕ} {K R : Type*} [CommRing K] [CommRing R]

/-- The second-coordinate carry for p-typical Witt addition. -/
def carry (p : ℕ) (a b : R) : R :=
  -∑ i ∈ (Finset.range p).erase 0, a^i * b^(p-i) * ((p.choose i / p : ℕ) : R)

theorem map_carry (φ : K →+* R) (p : ℕ) (a b : K) :
    φ (carry p a b) = carry p (φ a) (φ b) := by
  simp [carry]

theorem carry_scale (p : ℕ) (t a b : R) :
    carry p (t*a) (t*b) = t^p * carry p a b := by
  rw [carry, carry, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hip : i ≤ p := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  have hh : t^i * t^(p-i) = t^p := by rw [← pow_add, Nat.add_sub_of_le hip]
  rw [mul_pow, mul_pow, ← hh]
  ring

theorem carry_ghost (hp : p.Prime) (a b : R) :
    (p : R) * carry p a b = a^p + b^p - (a+b)^p := by
  have middle (i : ℕ) (hi : i ∈ (Finset.range p).erase 0) :
      (p : R) * (a^i*b^(p-i)*((p.choose i / p : ℕ) : R)) = a^i*b^(p-i)*(p.choose i : R) := by
    have hdiv := hp.dvd_choose_self (Finset.mem_erase.mp hi).1
      (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
    rw [mul_left_comm, ← Nat.cast_mul, Nat.mul_div_cancel' hdiv]
  rw [carry, mul_neg, Finset.mul_sum, Finset.sum_congr rfl middle, add_pow,
    Finset.sum_range_succ, ← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hp.pos)]
  simp only [pow_zero, Nat.sub_zero, Nat.sub_self, one_mul, mul_one, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one]
  ring

private theorem carry_assoc_int (hp : p.Prime) (a b c : Poly ℤ) :
    carry p a b + carry p (a+b) c = carry p b c + carry p a (b+c) := by
  apply mul_left_cancel₀ (show (p : Poly ℤ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [mul_add, mul_add, carry_ghost hp, carry_ghost hp, carry_ghost hp, carry_ghost hp, add_assoc]
  ring

theorem carry_assoc (hp : p.Prime) (a b c : R) :
    carry p a b + carry p (a+b) c = carry p b c + carry p a (b+c) := by
  let φ : Poly ℤ →+* R := eval₂Hom (Int.castRingHom R) (point a b c 0)
  have h := congrArg φ (carry_assoc_int hp (X x) (X y) (X z))
  simpa only [map_add, map_carry, φ, eval₂Hom_X', point] using h

/-- Add two pairs of Witt vectors coordinate by coordinate. -/
def add (p : ℕ) (a b : Point R) : Point R :=
  point (a x + b x) (a y + b y)
    (a z + b z + carry p (a x) (b x)) (a w + b w + carry p (a y) (b y))

theorem add_associative (hp : p.Prime) (a b c : Point R) :
    add p (add p a b) c = add p a (add p b c) := by
  funext i
  cases i <;> simp only [add, point]
  · exact add_assoc _ _ _
  · exact add_assoc _ _ _
  · rw [show a z + b z + carry p (a x) (b x) + c z +
        carry p (a x + b x) (c x) =
        a z + b z + c z + (carry p (a x) (b x) + carry p (a x + b x) (c x)) by ring,
        carry_assoc hp]
    ring
  · rw [show a w + b w + carry p (a y) (b y) + c w +
        carry p (a y + b y) (c y) =
        a w + b w + c w + (carry p (a y) (b y) + carry p (a y + b y) (c y)) by ring,
        carry_assoc hp]
    ring

theorem map_add_witt (φ : K →+* R) (p : ℕ) (a b : Point K) :
    φ ∘ add p a b = add p (φ ∘ a) (φ ∘ b) := by
  funext i
  cases i <;> simp [Function.comp, add, point, map_carry]

/-- Multiply both pairs by the same pair (g,h), using the characteristic p formula. -/
def mul (p : ℕ) (g h : R) (a : Point R) : Point R :=
  point (g*a x) (g*a y) (g^p*a z + a x^p*h) (g^p*a w + a y^p*h)

theorem map_mul_witt (φ : K →+* R) (p : ℕ) (g h : K) (a : Point K) :
    φ ∘ mul p g h a = mul p (φ g) (φ h) (φ ∘ a) := by
  funext i
  cases i <;> simp [Function.comp, mul, point]

/-- Scale a formal increment by the Teichmüller lift of g². -/
def scale (p : ℕ) (g : R) (a : Point R) : Point R :=
  point (g^2*a x) (g^2*a y) (g^(2*p)*a z) (g^(2*p)*a w)

private theorem absorb_second [Fact p.Prime] [CharP R p] (g h u r a b : R) :
    g^p*r + u^p*h + g^(2*p)*b + carry p (g*u) (g^2*a) =
      g^p*(r+g^p*b-a^p*h+carry p u (g*a)) + (u+g*a)^p*h := by
  rw [show g^2*a = g*(g*a) by ring, carry_scale, add_pow_char, mul_pow,
      two_mul, pow_add]
  ring

theorem absorb [Fact p.Prime] [CharP R p] (g h : R) (u a : Point R) :
    ∃ v : Point R, add p (mul p g h u) (scale p g a) = mul p g h v := by
  refine ⟨point (u x + g*a x) (u y + g*a y)
    (u z + g^p*a z - a x^p*h + carry p (u x) (g*a x))
    (u w + g^p*a w - a y^p*h + carry p (u y) (g*a y)), ?_⟩
  funext i
  cases i <;> simp only [add, mul, scale, point]
  · ring
  · ring
  · exact absorb_second g h _ _ _ _
  · exact absorb_second g h _ _ _ _

noncomputable def translate (p : ℕ) (a : Point K) : Poly K →+* Poly K :=
  eval₂Hom C (add p (C ∘ a) X)

theorem eval_translate (p : ℕ) (φ : K →+* R) (a : Point K) (t : Point R) (f : Poly K) :
    eval₂Hom φ t (translate p a f) = eval₂Hom φ (add p (φ ∘ a) t) f := by
  have h : (eval₂Hom φ t).comp (translate p a) = eval₂Hom φ (add p (φ ∘ a) t) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [translate]
    · intro i
      cases i <;> simp only [translate, add, point, RingHom.comp_apply, eval₂Hom_X',
        eval₂Hom_C, Function.comp_apply, map_add, map_carry]
  exact DFunLike.congr_fun h f

end Singmaster.Contact

