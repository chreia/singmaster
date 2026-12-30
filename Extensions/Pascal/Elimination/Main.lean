module

public import Pascal.Elimination.Shift
public import Pascal.Elimination.Compressed

/-!
# Elimination of both positive Witt slots

In two slots the eliminant is a nonzero bivariate polynomial evaluated at
the p-th powers of the two base coordinates. Its expression uses invariant
coefficients of weight at most 3p. All multipliers involve only base slots.
-/

@[expose] public section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p m n A d : ℕ} {f : Poly K}

/-- The finite linear combination and its uniform degree estimates. -/
structure Certificate (p m n A : ℕ) (f : Poly K) where
  B : Plane K
  S : Finset Exponent
  R : Exponent → Poly K
  ne_zero : B ≠ 0
  degree_left : B.degreeOf 0 ≤ A*m
  degree_right : B.degreeOf 1 ≤ A*n
  order : ∀ i ∈ S, cost (slotWeight p) i ≤ 3*p
  control : ∀ i, Control p m n 0 A (R i)
  identity : baseLift p B = ∑ i ∈ S, R i * invariantCoeff p i f

theorem Certificate.multiplier_degrees (c : Certificate p m n A f)
    (hm : 0 < m) (hn : 0 < n) (i : Exponent) :
    (c.R i).degreeOf x ≤ A*m*p ∧ (c.R i).degreeOf y ≤ A*n*p ∧
    (c.R i).degreeOf z = 0 ∧ (c.R i).degreeOf w = 0 :=
  row_degrees hm hn (c.control i)

theorem Certificate.order_eight (c : Certificate p m n A f)
    (i : Exponent) (hi : i ∈ c.S) : cost (slotWeight p) i ≤ 8*p :=
  (c.order i hi).trans (Nat.mul_le_mul_right _ (by decide))

theorem Certificate.translated (c : Certificate p m n A f) (u : Point K) :
    translate p u (baseLift p c.B) =
      ∑ i ∈ c.S, translate p u (c.R i) * translate p u (invariantCoeff p i f) := by
  rw [c.identity, map_sum]
  simp only [map_mul]

theorem Certificate.translated_control (c : Certificate p m n A f)
    (u : Point K) (i : Exponent) : Control p m n 0 A (translate p u (c.R i)) := by
  have h := c.control i
  refine ⟨h.first.translated p u ?_ ?_, h.second.translated p u ?_ ?_,
    h.rows.translated p u le_rfl le_rfl⟩ <;> simp [point]

variable [Fact p.Prime]

theorem Certificate.shifted_identity {g : Poly (ZMod p)} (c : Certificate p m n A g)
    (u : Point (ZMod p)) :
    baseLift p (shiftPlane (u x) (u y) c.B) =
      ∑ i ∈ c.S, translate p u (c.R i) * translate p u (invariantCoeff p i g) := by
  rw [← translate_baseLift_zmod]
  exact c.translated u

theorem Certificate.shifted_ne [CharP K p] (c : Certificate p m n A f) (u : Point K) :
    translate p u (baseLift p c.B) ≠ 0 :=
  translate_baseLift_ne u c.ne_zero

variable [IsDomain K] [CharP K p]

/-- All positive degree bounds are allowed below the indicated prime threshold. -/
theorem certificate (hp : (d+1)*(d+1) ≤ p) (hm : 0 < m) (hn : 0 < n)
    (hf : f ≠ 0) (h : Control p m n d A f) :
    Nonempty (Certificate p m n (A*((d+1)*(d+1))) f) := by
  obtain ⟨v,hv,hsize,hcomb,hzero⟩ := compressed_reduce hp hf h
  obtain ⟨S,R,horder,hR,he⟩ := hcomb.exists_sum
  have hbase := baseLift_ordinary hsize hzero
  obtain ⟨hleft,hright⟩ := ordinary_degrees (Fact.out : p.Prime).pos hm hn hsize
  have hne : ordinary p v ≠ 0 := by
    intro heq
    rw [heq, map_zero] at hbase
    exact hv hbase.symm
  exact ⟨⟨_, S, R, hne, hleft, hright, horder, hR, hbase.trans he⟩⟩

/-- The fixed degree budget from two-slot contact, independent of the prime and both lengths. -/
def contactBudget : ℕ := 375 * (3200*3200)

theorem budget_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < budget a b :=
  Nat.mul_pos ha (Nat.pow_pos (by decide))

theorem contactBudget_pos : 0 < contactBudget :=
  by decide

/-- The elimination step for the two-row contact polynomial. -/
theorem eliminate (hp : 3200*3200 ≤ p) (hm : 0 < m) (hn : 0 < n)
    (hf : f ≠ 0) (h : Bounds p m n f) :
    Nonempty (Certificate p m n contactBudget f) :=
  certificate hp hm hn hf (Control.of_bounds h)

/-- A contact polynomial and its certificate for the same prime and marks. -/
theorem exists_contact_certificate {h₁ h₂ : ℕ} (hp : 3200*3200 ≤ p)
    (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    (h₁p : 0 < h₁) (h₂p : 0 < h₂) (hh₁ : 50*h₁ ≤ 51*m) (hh₂ : 50*h₂ ≤ 51*n)
    (marks : Marks h₁ h₂ → Point (ZMod p)) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Bounds p m n f ∧
      (∀ a, ContactAt p (marks a) f) ∧ Nonempty (Certificate p m n contactBudget f) := by
  obtain ⟨f, hf, hb, ha⟩ := exists_contact hm hn h₁p h₂p hh₁ hh₂ marks
  exact ⟨f, hf, hb, ha, eliminate hp (by omega) (by omega) hf hb⟩

end Singmaster.Contact.Elimination

