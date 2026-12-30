module

public import Pascal.Contact.Count
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Four-variable coefficient arrays

The first two coordinates are base slots, and the other two are positive slots.
Triangle truncation retains the coefficients of low joint base degree.
-/

@[expose] public section

namespace Singmaster.Contact

open MvPolynomial

inductive Slot | x | y | z | w deriving DecidableEq

open Slot

instance : Fintype Slot where
  elems := {x, y, z, w}
  complete := by intro i; cases i <;> simp

theorem slot_univ : (Finset.univ : Finset Slot) = {x, y, z, w} := rfl

abbrev Exponent := Slot →₀ ℕ
abbrev Poly (K : Type*) [CommRing K] := MvPolynomial Slot K
abbrev Point (K : Type*) := Slot → K

def point {R : Type*} (a b c d : R) : Point R
  | x => a
  | y => b
  | z => c
  | w => d

noncomputable def exponent (a b c d : ℕ) : Exponent :=
  Finsupp.equivFunOnFinite.symm (point a b c d)

@[simp] theorem exponent_x (a b c d : ℕ) : exponent a b c d x = a := rfl
@[simp] theorem exponent_y (a b c d : ℕ) : exponent a b c d y = b := rfl
@[simp] theorem exponent_z (a b c d : ℕ) : exponent a b c d z = c := rfl
@[simp] theorem exponent_w (a b c d : ℕ) : exponent a b c d w = d := rfl

theorem exponent_recover (e : Exponent) : exponent (e x) (e y) (e z) (e w) = e := by
  ext i
  cases i <;> rfl

variable {n : ℕ} {K R : Type*} [CommRing K] [CommRing R]

def first (i : Tri n) : ℕ := i.2.val
def second (i : Tri n) : ℕ := i.1.val - (i.2.val+1)

theorem triangular (i : Tri n) : first i + second i < n := by
  unfold first second
  omega

theorem tri_ext {i j : Tri n} (h : first i = first j) (h' : second i = second j) : i = j := by
  rcases i with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases j with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
  change b = b' at h
  change a - (b+1) = a' - (b'+1) at h'
  change b < a at hb
  change b' < a' at hb'
  obtain rfl : a = a' := by omega
  obtain rfl : b = b' := h
  rfl

variable {I : Type*} [Fintype I]

/-- Encoding a finite coefficient list as a scalar polynomial. -/
noncomputable def encode (e : I → Exponent) : (I → K) →+ Poly K :=
  AddMonoidHom.mk' (fun a => ∑ i, monomial (e i) (a i))
    (by intro a b; simp [Finset.sum_add_distrib])

theorem encode_apply (e : I → Exponent) (a : I → K) :
    encode e a = ∑ i, monomial (e i) (a i) := rfl

theorem encode_coeff {e : I → Exponent} (he : Function.Injective e) (a : I → K) (i : I) :
    (encode e a).coeff (e i) = a i := by
  classical
  simp only [encode_apply, coeff_sum, coeff_monomial, he.eq_iff]
  simp

theorem encode_inj {e : I → Exponent} (he : Function.Injective e) :
    Function.Injective (encode (K := K) e) := by
  intro a b hab
  funext i
  rw [← encode_coeff he a i, ← encode_coeff he b i, hab]

theorem encode_support {e : I → Exponent} {a : I → K} {j : Exponent}
    (h : j ∈ (encode e a).support) : ∃ i, j = e i := by
  rw [encode_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (support_sum h)
  exact ⟨i, Finset.mem_singleton.mp (support_monomial_subset hi)⟩

def Bounds (p m n : ℕ) (f : Poly K) : Prop :=
  ∀ e ∈ f.support, e z < 77 ∧ e w < 77 ∧
    (e x + p * e z)*n + (e y + p * e w)*m ≤ 228*p*m*n

/-- Evaluation of a single four-variable monomial in the fixed coordinate order. -/
theorem monomial_eval (φ : K →+* R) (t : Point R) (i : Exponent) (a : K) :
    eval₂Hom φ t (monomial i a) =
      φ a * (t x ^ i x * (t y ^ i y * (t z ^ i z * t w ^ i w))) := by
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by intro; exact pow_zero _), slot_univ]
  simp

end Singmaster.Contact
