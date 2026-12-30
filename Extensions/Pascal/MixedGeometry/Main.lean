module

public import Pascal.MixedDecoder.Agreement
public import Pascal.Displacement.Ordinary
public import Pascal.Rectangle.Bridge

/-!
# Ordinary centers for the mixed decoder

The cross-product identity holds at every valid grid point. The two target
coordinates run through consecutive integers, so their reductions retain
all labels whenever the characteristic exceeds the side increment.
-/

@[expose] public section

namespace Singmaster.MixedGeometry

open Displacement (Rows Valid ordinary target auxiliary)
open MixedDecoder (Center)

variable {a b e x y p q : ℕ} {G : Rows e}

/-- The ordinary relation has exactly the factor lengths used by the decoder. -/
theorem center (hv : Valid a b e G) (i : Fin (e+1) × Fin (e+1)) :
    Center (a+b+3*e) (a+e) (b+2*e) (b+e) ((ordinary ℤ G).point i) :=
  hv.graph ℤ i

theorem target_center (h : Directions.Shift a b x y) (he : e ≤ a+b)
    (hx : 3*(a+b) ≤ x) (i : Fin (e+1) × Fin (e+1)) :
    Center (a+b+3*e) (a+e) (b+2*e) (b+e) ((ordinary ℤ (target a b x y e)).point i) :=
  center (Displacement.target_valid h he hx) i

theorem helper_center (a b x y : ℕ) (hq : e < q) (i : Fin (e+1) × Fin (e+1)) :
    Center (a+b+3*e) (a+e) (b+2*e) (b+e)
      ((ordinary ℤ (auxiliary a b x y e q)).point i) :=
  center (Displacement.auxiliary_valid a b x y hq) i

private theorem center_of_cross (i : Fin (e+1) × Fin (e+1))
    (hx : G.x i.1 ≤ G.y i.2) (hc : b+e ≤ G.y i.2)
    (h : G.u i * Displacement.mixed a b e (G.x i.1) (G.y i.2) =
      G.v i * (G.x i.1).descFactorial (a+b+3*e)) :
    Center (a+b+3*e) (a+e) (b+2*e) (b+e) ((ordinary ℤ G).point i) := by
  change (G.u i : ℤ) * Displacement.R a b e (G.x i.1 : ℤ) (G.y i.2 : ℤ) =
    (G.v i : ℤ) * Products.P (a+b+3*e) (G.x i.1 : ℤ)
  rw [Displacement.R_natCast _ hx hc, Products.P_natCast, ← Nat.cast_mul, ← Nat.cast_mul, h]

/-- At targets the center identity holds for every window length. -/
theorem target_center_all (h : Directions.Shift a b x y) (i : Fin (e+1) × Fin (e+1)) :
    Center (a+b+3*e) (a+e) (b+2*e) (b+e) ((ordinary ℤ (target a b x y e)).point i) := by
  apply center_of_cross
  · change y+(a+b)+i.1.val ≤ x+y+(a+b)+e+i.2.val
    omega
  · change _ ≤ x+y+(a+b)+e+i.2.val
    omega
  · rw [(Displacement.target_v h i).1, (Displacement.target_u a b x y e i).1]
    ac_rfl

/-- At helpers both sides use the same three factors, even when the lifted
coordinates repeat or the modulus is zero. -/
theorem helper_center_all (a b x y e q : ℕ) (i : Fin (e+1) × Fin (e+1)) :
    Center (a+b+3*e) (a+e) (b+2*e) (b+e)
      ((ordinary ℤ (auxiliary a b x y e q)).point i) := by
  let G := auxiliary a b x y e q
  have hy : 2*(a+b+3*e)+q < G.y i.2 := Products.lt_liftAbove _ _ _
  apply center_of_cross
  · change G.x i.1 ≤ G.y i.2
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [G, auxiliary, target, Products.liftAbove, Nat.zero_mul, Nat.add_zero, Nat.mod_zero]
      omega
    · have hx : G.x i.1 ≤ a+b+3*e+q := (Displacement.auxiliary_x a b x y e hq i.1).2.1
      omega
  · change b+e ≤ G.y i.2
    omega
  · exact mul_right_comm (Displacement.scalar q (Displacement.W a b y))
      ((G.x i.1).descFactorial (a+b+3*e)) (Displacement.mixed a b e (G.x i.1) (G.y i.2))

theorem castPoint (K : Type*) [Field K] (G : Rows e) :
    Rectangle.castPoint K (ordinary ℤ G).point = (ordinary K G).point :=
  funext fun i => funext (Displacement.ordinary_cast K G i)

/-- Only the number of steps in the interval matters for injectivity. -/
theorem interval_injective (K : Type*) [CommRing K] [CharP K p] (n : ℕ) (hp : e < p) :
    Function.Injective (fun i : Fin (e+1) => ((n + i.val : ℕ) : K)) := by
  intro i j hij
  simp only [Nat.cast_add, add_right_inj] at hij
  exact Fin.ext (Grid.small_cast_injective (by omega) (by omega) hp hij)

theorem target_x (a b x y : ℕ) (hp : e < p) :
    Function.Injective (ordinary (ZMod p) (target a b x y e)).x :=
  interval_injective (ZMod p) (y+(a+b)) hp

theorem target_y (a b x y : ℕ) (hp : e < p) :
    Function.Injective (ordinary (ZMod p) (target a b x y e)).y :=
  interval_injective (ZMod p) (x+y+(a+b)+e) hp

end Singmaster.MixedGeometry
