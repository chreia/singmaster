module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators

/-!
# Rectangles of bivariate polynomials

A rectangle with bounds a,b is recorded by an array of (a+1)(b+1) coefficients.
The same coordinates also encode boxes with an empty side.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Affine
open MvPolynomial

abbrev Poly (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K] {i j : Fin 2} {a b : ℕ}

/-- The exponent with entries x and y on the two axes. -/
def bi (i j : Fin 2) (x y : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single i x + Finsupp.single j y

theorem bi_i (h : i ≠ j) (x y : ℕ) : bi i j x y i = x := by
  simp [bi, h]

theorem bi_j (h : i ≠ j) (x y : ℕ) : bi i j x y j = y := by
  simp [bi, h.symm]

theorem bi_recover (h : i ≠ j) (e : Fin 2 →₀ ℕ) : bi i j (e i) (e j) = e := by
  ext k
  have hk : k = i ∨ k = j := by omega
  rcases hk with rfl | rfl
  · exact bi_i h _ _
  · exact bi_j h _ _

abbrev Table (K : Type*) (a b : ℕ) := Fin a × Fin b → K

def pack (i j : Fin 2) (w : Table K a b) : Poly K :=
  ∑ r, monomial (bi i j r.1.val r.2.val) (w r)

theorem coeff_pack (h : i ≠ j) (w : Table K a b) (r : Fin a × Fin b) :
    (pack i j w).coeff (bi i j r.1.val r.2.val) = w r := by
  unfold pack
  rw [coeff_sum, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
  · simp only [coeff_monomial, ite_true]
  intro s _ hsr
  rw [coeff_monomial, ite_eq_right]
  intro he
  apply hsr
  apply Prod.ext
  · apply Fin.ext
    simpa only [bi_i h] using congrArg (fun e : Fin 2 →₀ ℕ => e i) he
  · apply Fin.ext
    simpa only [bi_j h] using congrArg (fun e : Fin 2 →₀ ℕ => e j) he

theorem pack_inj (h : i ≠ j) :
    Function.Injective (pack (K := K) (a := a) (b := b) i j) := by
  intro w w' he
  funext r
  rw [← coeff_pack h w r, ← coeff_pack h w' r, he]

theorem pack_bounds (h : i ≠ j) (w : Table K a b) (e : Fin 2 →₀ ℕ)
    (he : e ∈ (pack i j w).support) : e i < a ∧ e j < b := by
  by_contra hn
  apply mem_support_iff.mp he
  unfold pack
  rw [coeff_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [coeff_monomial, ite_eq_right]
  rintro rfl
  rw [bi_i h, bi_j h] at hn
  exact hn ⟨r.1.isLt, r.2.isLt⟩

theorem sub_pack_bounds (h : i ≠ j) (w w' : Table K a b)
    (hne : pack i j w - pack i j w' ≠ 0) :
    (pack i j w - pack i j w').degreeOf i < a ∧
    (pack i j w - pack i j w').degreeOf j < b := by
  have hall (e : Fin 2 →₀ ℕ) (he : e ∈ (pack i j w - pack i j w').support) :
      e i < a ∧ e j < b := by
    by_cases hem : e ∈ (pack i j w).support
    · exact pack_bounds h w e hem
    apply pack_bounds h w' e
    rw [mem_support_iff]
    rw [mem_support_iff] at he hem
    rw [coeff_sub, not_ne_iff.mp hem, zero_sub] at he
    exact neg_ne_zero.mp he
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
  have hp := hall e he
  constructor
  · have heq : (pack i j w - pack i j w').degreeOf i ≤ a - 1 :=
      degreeOf_le_iff.mpr fun e he => Nat.le_sub_one_of_lt (hall e he).1
    omega
  · have heq : (pack i j w - pack i j w').degreeOf j ≤ b - 1 :=
      degreeOf_le_iff.mpr fun e he => Nat.le_sub_one_of_lt (hall e he).2
    omega

def rect (K : Type*) [Field K] (i j : Fin 2) (a b : ℕ) : Set (Poly K) :=
  {f | f.degreeOf i ≤ a ∧ f.degreeOf j ≤ b}

theorem rect_finite [Finite K] (h : i ≠ j) (a b : ℕ) :
    (rect K i j a b).Finite := by
  let φ : rect K i j a b → Table K (a+1) (b+1) :=
    fun f r => f.val.coeff (bi i j r.1.val r.2.val)
  apply Finite.of_injective φ
  intro f g he
  apply Subtype.ext
  apply MvPolynomial.ext
  intro e
  by_cases hb : e i ≤ a ∧ e j ≤ b
  · have hx := congrFun he (⟨e i, by omega⟩, ⟨e j, by omega⟩)
    simpa only [φ, bi_recover h] using hx
  have hz (p : rect K i j a b) : p.val.coeff e = 0 := by
    by_contra hn
    have hm := mem_support_iff.mpr hn
    exact hb ⟨degreeOf_le_iff.mp p.property.1 e hm, degreeOf_le_iff.mp p.property.2 e hm⟩
  rw [hz f, hz g]

end Singmaster.Affine

