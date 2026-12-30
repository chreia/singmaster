module

public import Pascal.MixedPair.Selection
public import Pascal.MixedGrid.Main
public import Pascal.Displacement.Target
public import Pascal.Decoder.Coordinates

/-!
# Simultaneous nonvanishing at the grid of displaced targets

The two primary coordinates give exactly the separated rectangular window.
The first quotient coordinate cannot vanish because the first marked product
is nonzero at every point of that window.
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph MvPolynomial
open Singmaster.Displacement (target ordinary)
open Singmaster.Decoder (wEval coordinates)

variable {p a b x y e M D : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem size_of_threshold (hm : 10000 ≤ M)
    (hp : MixedGrid.threshold contactBudget M x y < p) :
    M+3*(M/200/50) < p ∧ 3200*3200 ≤ p := by
  have h₀ : 4*M*(2*M) < p := (max_lt_iff.mp (max_lt_iff.mp hp).1).1
  have h₁ : 4*M ≤ 4*M*(2*M) := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : 40000*20000 ≤ 4*M*(2*M) := Nat.mul_le_mul (by omega) (by omega)
  omega

private def label (p a b x y e : ℕ) [Fact p.Prime] (i : Fin (e+1) × Fin (e+1)) :
    Fin 4 → Graph.W p (ZMod p) :=
  fun j => (((ordinary ℤ (target a b x y e)).point i j) : Graph.W p (ZMod p))

private theorem rows_eq :
    (fun i => (coordinates (label p a b x y e i) (.inl Slot.x),
               coordinates (label p a b x y e i) (.inl Slot.y))) =
      Grid.windowPoint (ZMod p) (y+(a+b)) (x+y+(a+b)+e) e e := by
  funext i
  change ((label p a b x y e i 0).lo, (label p a b x y e i 1).lo) = _
  simp only [label, Displacement.ordinary_point, Int.cast_natCast, Graph.W.nat_lo]
  rfl

private theorem quotient_ne
    (hq : Affine.good Finset.univ
      (Grid.windowPoint (ZMod p) (y+(a+b)) (x+y+(a+b)+e) e e)
      (Affine.axis (ZMod p) 0 (a+b+3*e) 1))
    (i : Fin (e+1) × Fin (e+1)) :
    coordinates (label p a b x y e i) (.inr Slot.x) ≠ 0 := by
  have hi := hq i (Finset.mem_univ _)
  rw [Affine.axis, pow_one, Products.map_P, Grid.atPoint_X, Grid.xy_zero] at hi
  change Products.P _ ((target a b x y e).x i.1 : ZMod p) ≠ 0 at hi
  rw [Products.P_natCast, (Displacement.target_u a b x y e i).1, Nat.cast_mul] at hi
  change (label p a b x y e i 2).lo ≠ 0
  simp only [label, Displacement.ordinary_point, Int.cast_natCast, Graph.W.nat_lo]
  exact right_ne_zero_of_mul hi

theorem window_of_available (ha : 0 < a) (hb : 0 < b) (h : Directions.Shift a b x y)
    (he : e ≤ a+b) (hlarge : 200000000*contactBudget ≤ a+b)
    (hx : (a+b)^(MixedGrid.exponent contactBudget) < x)
    (hp : MixedGrid.threshold contactBudget (a+b+3*e) x y < p)
    (hD : 6*contactBudget+6 ≤ D)
    (hf : Available p (a+b+3*e) (a+e) (b+2*e) (b+e)) :
    ∃ F G : Jet (ZMod p),
      Paired p (a+b+3*e) (a+e) (b+2*e) (b+e) D (totalBudget contactBudget D) F G ∧
      ∀ i, wEval (fun j => (((ordinary ℤ (target a b x y e)).point i j) :
          Graph.W p (ZMod p))) F ≠ 0 := by
  have hB := contactBudget_pos
  have hm : 10000 ≤ a+b+3*e := by omega
  have hT := MixedGrid.window_card (ZMod p) he rfl hB hlarge hp
  have hg := MixedGrid.window_good (ZMod p) he rfl hB hlarge h.range.2
    (MixedGrid.clear_explicit ha hb h rfl hB hlarge hx) hp 1
  have hu := fun i (_ : i ∈ Finset.univ) => quotient_ne hg i
  rw [← rows_eq] at hg
  have ht : ∀ {f : Plane (ZMod p)}, f ≠ 0 → f.degreeOf 0 ≤ contactBudget*(a+b+3*e) →
      f.degreeOf 1 ≤ contactBudget*(a+b+3*e) →
      Nonempty (MixedGrid.Transfer contactBudget (a+b+3*e) D Finset.univ
        (fun i => (coordinates (label p a b x y e i) (.inl Slot.x),
                   coordinates (label p a b x y e i) (.inl Slot.y))) f) := by
    rw [rows_eq]
    exact fun hn h₁ h₂ =>
      MixedGrid.transfer_window ha hb h rfl he rfl hB hlarge hx hp hn h₁ h₂ D
  obtain ⟨F,G,hfg,hF⟩ := of_available (u := fun i => coordinates (label p a b x y e i))
    (by omega) (by omega) (by omega) (size_of_threshold hm hp).2 hD hf ht hT hu hg
  exact ⟨F,G,hfg,fun i => hF i (Finset.mem_univ _)⟩

end Singmaster.MixedPair
