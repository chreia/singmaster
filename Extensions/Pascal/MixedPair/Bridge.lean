module

public import Pascal.MixedPair.Combine
public import Pascal.MixedGrid.Transfer
public import Pascal.Pair.Bridge

/-!
# From the rectangular transfer to one mixed pair

The eliminant and its translates have equal row scales. Only the affine
identity uses the longer axis in Y. Its powers are transferred by the
square identity before the two representatives are assembled.
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph Slot MvPolynomial
open Singmaster.Pair (Controlled rowMap rowMap_axis_first rowMap_axis_second translated_rows eval_rows)

variable {τ : Type*} {p M A B c E D : ℕ} [Fact p.Prime]
  {f : Poly (ZMod p)} {T : Finset τ}

def Shifts (p M A B c : ℕ) [Fact p.Prime] (f : Poly (ZMod p)) : Prop :=
  ∀ s ∈ Grid.shiftBox (M/200) (M/200), ∀ r : Exponent, cost (slotWeight p) r ≤ 8*p →
    Bounds p M M (translate p (backward p s) (invariantCoeff p r f)) ∧
    Collapse.Replacement p M A B c (translate p (backward p s) (invariantCoeff p r f))

private theorem rectangle {H : Plane (ZMod p)}
    (hH : H ∈ Affine.rect (ZMod p) 0 1 ((2*D+4*E)*M) ((4*D+4*E)*M)) :
    Controlled p M M (2*(4*D+4*E)) 0 (rowMap p H) := by
  rw [two_mul]
  exact Controlled.rows p (hH.1.trans (Nat.mul_le_mul_right _ (by omega))) hH.2

theorem shifted_part (g : Certificate p M M E f) (hm : 0 < M) (hM : A+B=M)
    (hr : Shifts p M A B c f) {s : ℕ × ℕ} (hs : s ∈ Grid.shiftBox (M/200) (M/200))
    {H : Plane (ZMod p)}
    (hH : H ∈ Affine.rect (ZMod p) 0 1 ((2*D+4*E)*M) ((4*D+4*E)*M))
    {φ : Jet (ZMod p) →+* ZMod p} (hu : φ (v₁ p) ≠ 0) (hq : φ (q₁ p M) ≠ 0) :
    Part p M A B c (multiplierBudget E D) D φ
      (q₁ p M ^382 * rowMap p H * rowMap p (Grid.translate s g.B)) := by
  rw [translated_rows g, Finset.mul_sum]
  apply Part.sum
  intro i hi
  rw [← mul_assoc]
  obtain ⟨hF,L,hL,he⟩ := hr s hs i (g.order_eight i hi)
  have h₂ := Controlled.insert (g.translated_control (backward p s) i)
  have h₃ := ((Controlled.first_power p M M 382).times (rectangle hH)).times h₂
  exact Part.atom hu hq (Split.of_control hm hM h₃)
    (Controlled.insert (Control.of_bounds hF)) (Controlled.of_width hL) he

/-- Apply the two certificates to all the target labels simultaneously. -/
theorem of_transfer (g : Certificate p M M E f) {u : τ → Increment → ZMod p}
    (v : MixedGrid.Transfer E M D T (fun t => (u t (.inl x), u t (.inl y))) g.B)
    (hm : 0 < M) (hM : A+B=M) (hc : c+A ≤ 2*M) (hD : 6*E+6 ≤ D)
    (hr : Shifts p M A B c f) (hT : T.card < Fintype.card (ZMod p))
    (hu : ∀ t ∈ T, u t (.inr x) ≠ 0)
    (hq : Affine.good T (fun t => (u t (.inl x), u t (.inl y)))
      (Affine.axis (ZMod p) 0 M 1)) :
    ∃ a b : Jet (ZMod p), Paired p M A B c D (totalBudget E D) a b ∧
      ∀ t ∈ T, eval (u t) a ≠ 0 := by
  apply simultaneous (φ := fun t => eval (u t)) hT
  intro t ht
  have hv : eval (u t) (v₁ p) ≠ 0 := by
    rw [v₁, map_pow, eval_X]
    exact pow_ne_zero _ (hu t ht)
  have hq' : eval (u t) (q₁ p M) ≠ 0 := by
    rw [← pow_one (q₁ p M), ← rowMap_axis_first, eval_rows]
    exact hq t ht
  have hgood : eval (u t) (q₁ p M ^382 * rowMap p v.A) ≠ 0 := by
    rw [map_mul, map_pow, eval_rows]
    exact mul_ne_zero (pow_ne_zero _ hq') (v.nonvanishing t ht)
  have hsum : Part p M A B c (multiplierBudget E D) D (eval (u t))
      (q₁ p M ^382 * rowMap p (∑ s, v.H s * Grid.translate s.val g.B)) := by
    rw [map_sum, Finset.mul_sum]
    apply Part.sum
    intro s _
    rw [map_mul, ← mul_assoc]
    exact shifted_part g hm hM hr s.property (v.bound s) hv hq'
  have hA := (Controlled.first_power p M M 382).times
    (Controlled.rows p v.degree_left v.degree_right)
  have hH := rectangle v.bound₀
  have hJ := rectangle v.bound₁
  refine Part.finish hM hc (by unfold multiplierBudget; omega) hv hgood
    (hA.mono (by omega) le_rfl)
    (hH.mono (by unfold multiplierBudget; omega) le_rfl)
    (hJ.mono (by unfold multiplierBudget; omega) le_rfl) ?_ hsum
  rw [v.identity, map_sub, mul_sub, map_add, map_mul, map_mul,
    rowMap_axis_first, rowMap_axis_second]

end Singmaster.MixedPair
