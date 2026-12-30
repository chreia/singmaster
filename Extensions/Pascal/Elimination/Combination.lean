module

public import Pascal.Elimination.Control
public import Pascal.Graph.Composition

/-!
# Linear combinations with bounded multipliers

The coefficients are polynomials in the base slots alone. Differentiating
a combination raises the jet order by at most one, since extraction twice
is a scalar combination of coefficients of the combined weight.
-/

@[expose] public section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p m n A B r s : ℕ}
    {a b : Slot} {f g h u : Poly K}

/-- Finite sums of jets of order at most r, with multiplier budget A. -/
inductive Combination (p m n A r : ℕ) (f : Poly K) : Poly K → Prop
  | zero : Combination p m n A r f 0
  | term {i : Exponent} {u : Poly K} (order : cost (slotWeight p) i ≤ r)
      (small : Control p m n 0 A u) :
      Combination p m n A r f (u * invariantCoeff p i f)
  | plus {g h : Poly K} :
      Combination p m n A r f g → Combination p m n A r f h →
      Combination p m n A r f (g + h)

namespace Combination

theorem self (p m n A r : ℕ) (f : Poly K) : Combination p m n A r f f := by
  simpa only [invariant_zero, map_one, one_mul] using
    (term (f := f) (i := 0) (r := r) (by simp [cost])
      (Control.constant (p := p) (m := m) (n := n) (A := A) (1 : K)))

theorem mono (hg : Combination p m n A r f g) (hAB : A ≤ B) (hrs : r ≤ s) :
    Combination p m n B s f g := by
  induction hg with
  | zero => exact zero
  | term hi hu => exact term (hi.trans hrs) (hu.mono hAB)
  | plus _ _ ih ih' => exact ih.plus ih'

theorem sum {ι : Type*} {S : Finset ι} {F : ι → Poly K}
    (h : ∀ j ∈ S, Combination p m n A r f (F j)) :
    Combination p m n A r f (∑ j ∈ S, F j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).plus
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem times (hg : Combination p m n A r f g) (hu : Control p m n 0 B u) :
    Combination p m n (B+A) r f (u*g) := by
  induction hg with
  | zero => rw [mul_zero]; exact zero
  | term hi hv => rw [← mul_assoc]; exact term hi (hu.times hv)
  | plus _ _ ih ih' => rw [mul_add]; exact ih.plus ih'

theorem neg (hg : Combination p m n A r f g) : Combination p m n A r f (-g) := by
  simpa using hg.times (Control.constant (A := 0) (-1 : K))

theorem minus (hg : Combination p m n A r f g) (hh : Combination p m n A r f h) :
    Combination p m n A r f (g-h) := by
  rw [sub_eq_add_neg]
  exact hg.plus hh.neg

theorem deriv [Fact p.Prime] (hg : Combination p m n A r f g) (hr : Row a b) :
    Combination p m n A (r+1) f (D p a b g) := by
  induction hg with
  | zero =>
    rw [show D p a b (0 : Poly K) = 0 by simp [D]]
    exact zero
  | @term i v hi hv =>
    rw [D_mul]
    refine (term (Nat.le_succ_of_le hi) (hv.deriv hr)).plus ?_
    rw [← invariant_first hr]
    obtain ⟨S,c,hc,he⟩ := invariant_comp (p := p) (Finsupp.single a 1) i f
    rw [he, Finset.mul_sum]
    apply sum
    intro j hj
    rw [← mul_assoc]
    have ha : cost (slotWeight p) (Finsupp.single a 1) = 1 := by
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [cost, slotWeight, point]
    have hle := hc j hj
    rw [ha] at hle
    refine term (by omega) ?_
    simpa using hv.times (Control.constant (A := 0) (c j))
  | @plus g h _ _ ih ih' =>
    rw [show D p a b (g+h) = D p a b g + D p a b h by
      simp only [D, map_add, mul_add]
      ring]
    exact ih.plus ih'

/-- A single coefficient function works for every sufficiently large summation set. -/
theorem coefficients (hg : Combination p m n A r f g) :
    ∃ R : Exponent → Poly K, (∀ i, Control p m n 0 A (R i)) ∧
      ∀ S : Finset Exponent, (∀ i, cost (slotWeight p) i ≤ r → i ∈ S) →
        g = ∑ i ∈ S, R i * invariantCoeff p i f := by
  classical
  have hzero : Control p m n 0 A (0 : Poly K) := by
    simpa using (Control.constant (p := p) (m := m) (n := n) (A := A) (0 : K))
  induction hg with
  | zero => exact ⟨fun _ => 0, fun _ => hzero, by simp⟩
  | @term i u hi hu =>
    refine ⟨fun j => if j = i then u else 0, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · exact hu
      · exact hzero
    · intro S hS
      simp [ite_mul, hS i hi]
  | plus _ _ ih ih' =>
    obtain ⟨R, hR, h⟩ := ih
    obtain ⟨R', hR', h'⟩ := ih'
    refine ⟨fun i => R i + R' i, fun i => (hR i).plus (hR' i), ?_⟩
    intro S hS
    rw [h S hS, h' S hS]
    simp only [add_mul, Finset.sum_add_distrib]

theorem exists_sum [Fact p.Prime] (hg : Combination p m n A r f g) :
    ∃ (S : Finset Exponent) (R : Exponent → Poly K),
      (∀ i ∈ S, cost (slotWeight p) i ≤ r) ∧ (∀ i, Control p m n 0 A (R i)) ∧
      g = ∑ i ∈ S, R i * invariantCoeff p i f := by
  classical
  obtain ⟨R, hR, h⟩ := hg.coefficients
  let F : (Slot → Fin (r+1)) → Exponent := fun v => exponent (v x) (v y) (v z) (v w)
  let S := (Finset.univ.image F).filter (fun i => cost (slotWeight p) i ≤ r)
  refine ⟨S, R, fun i hi => (Finset.mem_filter.mp hi).2, hR, h S ?_⟩
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, hi⟩
  have hp := (Fact.out : p.Prime).pos
  have hb : ∀ s, i s < r+1 := by
    simp only [cost,slotWeight,point,one_mul] at hi
    have hz := Nat.mul_le_mul_right (i z) (show 1 ≤ p from hp)
    have hw := Nat.mul_le_mul_right (i w) (show 1 ≤ p from hp)
    intro s
    cases s <;> omega
  exact ⟨fun s => ⟨i s,hb s⟩, Finset.mem_univ _, exponent_recover i⟩

end Combination

end Singmaster.Contact.Elimination
