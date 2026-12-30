module

public import Pascal.Pair.Lift

/-!
# From the affine transfer to simultaneous polynomial representatives
-/

@[expose] public section

namespace Singmaster.Pair

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph Slot MvPolynomial

variable {τ : Type*} {p m n A D : ℕ} [Fact p.Prime]
  {f : Poly (ZMod p)} {T : Finset τ}

/-- Row budget for each multiplier before the low-degree split. -/
def multiplierBudget (A D : ℕ) := 382 + (D+4*A + (D+4*A)) + A

/-- All non-row degrees and the higher row degree have this common bound. -/
def totalBudget (A D : ℕ) := pairBudget (multiplierBudget A D) D

def Shifts (p m n : ℕ) [Fact p.Prime] (f : Poly (ZMod p)) : Prop :=
  ∀ s ∈ Grid.shiftBox m n, ∀ r : Exponent, cost (slotWeight p) r ≤ 8*p →
    Bounds p m n (translate p (backward p s) (invariantCoeff p r f)) ∧
    Replacement p m n (translate p (backward p s) (invariantCoeff p r f))

theorem shifted_part (c : Certificate p m n A f) (hm : 0 < m) (hn : 0 < n)
    (hr : Shifts p m n f) {s : ℕ × ℕ} (hs : s ∈ Grid.shiftBox m n)
    {H : Plane (ZMod p)}
    (hH : H ∈ Affine.rect (ZMod p) 0 1 ((D+4*A)*m) ((D+4*A)*n))
    {φ : Jet (ZMod p) →+* ZMod p} (hu : φ (v₁ p) ≠ 0) (hq : φ (q₁ p m) ≠ 0) :
    Part p m n (multiplierBudget A D) D φ
      (q₁ p m ^382 * rowMap p H * rowMap p (Grid.translate s c.B)) := by
  rw [translated_rows c, Finset.mul_sum]
  apply Part.sum
  intro i hi
  rw [← mul_assoc]
  obtain ⟨hF,L,hL,he⟩ := hr s hs i (c.order_eight i hi)
  have h₁ := Controlled.rows p hH.1 hH.2
  have h₂ := Controlled.insert (c.translated_control (backward p s) i)
  have h₃ := ((Controlled.first_power p m n 382).times h₁).times h₂
  exact Part.atom hu hq (Split.of_control hm hn h₃)
    (Controlled.insert (Control.of_bounds hF)) (Controlled.of_width hL) he

theorem eval_rows (u : Increment → ZMod p) (H : Plane (ZMod p)) :
    eval u (rowMap p H) = Grid.atPoint (u (.inl x)) (u (.inl y)) H := by
  have fixed (a : ZMod p) : a^p = a := by
    change frobenius (ZMod p) p a = a
    rw [← ZMod.natCast_zmod_val a, map_natCast]
  have h : (eval u).comp (rowMap p) = Grid.atPoint (u (.inl x)) (u (.inl y)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [fixed]
  exact DFunLike.congr_fun h H

/-- Apply the two certificates to all the target labels simultaneously. -/
theorem of_transfer (c : Certificate p m n A f)
    {u : τ → Increment → ZMod p}
    (g : Grid.Transfer A m n D T (fun t => (u t (.inl x), u t (.inl y))) c.B)
    (hm : 0 < m) (hn : 0 < n) (hD : 6*A+6 ≤ D) (hr : Shifts p m n f)
    (hT : T.card < Fintype.card (ZMod p))
    (hu : ∀ t ∈ T, u t (.inr x) ≠ 0)
    (hq : Affine.good T (fun t => (u t (.inl x), u t (.inl y)))
      (Affine.axis (ZMod p) 0 m 1)) :
    ∃ a b : Jet (ZMod p), Paired p m n D (totalBudget A D) a b ∧
      ∀ t ∈ T, eval (u t) a ≠ 0 := by
  apply simultaneous (φ := fun t => eval (u t)) hT
  intro t ht
  have hv : eval (u t) (v₁ p) ≠ 0 := by
    rw [v₁, map_pow, eval_X]
    exact pow_ne_zero _ (hu t ht)
  have hq' : eval (u t) (q₁ p m) ≠ 0 := by
    rw [← pow_one (q₁ p m), ← rowMap_axis_first, eval_rows]
    exact hq t ht
  have hgood : eval (u t) (q₁ p m ^382 * rowMap p g.A) ≠ 0 := by
    rw [map_mul, map_pow, eval_rows]
    exact mul_ne_zero (pow_ne_zero _ hq') (g.nonvanishing t ht)
  have hsum : Part p m n (multiplierBudget A D) D (eval (u t))
      (q₁ p m ^382 * rowMap p (∑ s, g.H s * Grid.translate s.val c.B)) := by
    rw [map_sum, Finset.mul_sum]
    apply Part.sum
    intro s _
    rw [map_mul, ← mul_assoc]
    exact shifted_part c hm hn hr s.property (g.bound s) hv hq'
  have hA := (Controlled.first_power p m n 382).times
    (Controlled.rows p g.degree_left g.degree_right)
  have hH := Controlled.rows p g.bound₀.1 g.bound₀.2
  have hJ := Controlled.rows p g.bound₁.1 g.bound₁.2
  refine Part.finish (by unfold multiplierBudget; omega) hv hgood
    (hA.mono (by omega) le_rfl)
    (hH.mono (by unfold multiplierBudget; omega) le_rfl)
    (hJ.mono (by unfold multiplierBudget; omega) le_rfl) ?_ hsum
  rw [g.identity, map_sub, mul_sub, map_add, map_mul, map_mul,
    rowMap_axis_first, rowMap_axis_second]

end Singmaster.Pair
