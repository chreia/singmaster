module

public import Pascal.Direction.Limit
public import Pascal.Products.Families

/-!
# Integer coordinates for the mixed factorial equation

The two lists of row arguments vary independently. Both remaining
coordinates may depend on a pair of labels. The arithmetic relation
over the natural numbers gives a polynomial identity in every ring.
-/

@[expose] public section

namespace Singmaster.Displacement

open Products

/-- Common integer divisor of the two enlarged products at the target. -/
def W (a b y : ℕ) := (y+(a+b)).descFactorial (a+b)

/-- The mixed product on natural arguments. -/
def mixed (a b e X Y : ℕ) : ℕ :=
  (Y-(b+e)).descFactorial (a+e) * (Y-X).descFactorial (b+2*e)

/-- The same product on ring arguments. -/
def R {K : Type*} [CommRing K] (a b e : ℕ) (X Y : K) : K :=
  P (a+e) (Y-↑(b+e)) * P (b+2*e) (Y-X)

abbrev Rows (e : ℕ) := Grid (Fin (e+1)) (Fin (e+1)) ℕ

variable {a b e x y : ℕ}

def ordinary (K : Type*) [NatCast K] (F : Rows e) :
    Grid (Fin (e+1)) (Fin (e+1)) K where
  x i := F.x i
  y i := F.y i
  u i := F.u i
  v i := F.v i

theorem ordinary_point (K : Type*) [NatCast K] (F : Rows e) (i : Fin (e+1) × Fin (e+1)) :
    (ordinary K F).point i = fun j => (F.point i j : K) := by
  funext j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem ordinary_cast (K : Type*) [CommRing K] (F : Rows e)
    (i : Fin (e+1) × Fin (e+1)) (j : Fin 4) :
    ((ordinary ℤ F).point i j : K) = (ordinary K F).point i j := by
  rw [ordinary_point,ordinary_point,Int.cast_natCast]

theorem W_pos (a b y : ℕ) : 0 < W a b y := Nat.descFactorial_pos.mpr (by omega)

theorem W_lower (a b y : ℕ) : y^(a+b) ≤ W a b y :=
  (Nat.pow_le_pow_left (by omega : y ≤ y+(a+b)+1-(a+b)) _).trans
    (Nat.pow_sub_le_descFactorial _ _)

theorem W_eq (h : Directions.Shift a b x y) :
    W a b y = (x+y+a).descFactorial a * x.descFactorial b := h.factors

theorem R_natCast {K : Type*} [CommRing K] (a : ℕ) (hx : x ≤ y) (hc : b+e ≤ y) :
    R a b e (x:K) (y:K) = (mixed a b e x y : K) := by
  rw [R,← Nat.cast_sub hc,← Nat.cast_sub hx,P_natCast,P_natCast,mixed,Nat.cast_mul]

structure Valid (a b e : ℕ) (F : Rows e) : Prop where
  x_injective : Function.Injective F.x
  y_injective : Function.Injective F.y
  le_x : ∀ i, a+b+3*e ≤ F.x i
  le_y : ∀ j, b+e+(a+e) ≤ F.y j
  le_diff : ∀ i j, F.x i+(b+2*e) ≤ F.y j
  u_pos : ∀ i, 0 < F.u i
  v_pos : ∀ i, 0 < F.v i
  cross : ∀ i, F.u i * mixed a b e (F.x i.1) (F.y i.2) =
    F.v i * (F.x i.1).descFactorial (a+b+3*e)

namespace Valid

variable {F : Rows e} (h : Valid a b e F)

include h

theorem P_ne_zero (K : Type*) [CommRing K] [CharZero K] (i : Fin (e+1)) :
    P (a+b+3*e) ((ordinary K F).x i) ≠ 0 := by
  change P _ (F.x i : K) ≠ 0
  rw [P_natCast]
  exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (h.le_x i)).ne'

theorem R_ne_zero (K : Type*) [CommRing K] [CharZero K] (i j : Fin (e+1)) :
    R a b e ((ordinary K F).x i) ((ordinary K F).y j) ≠ 0 := by
  have hy := h.le_y j
  have hd := h.le_diff i j
  change R a b e (F.x i : K) (F.y j : K) ≠ 0
  rw [R_natCast _ (by omega) (by omega)]
  exact Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega))
    (Nat.descFactorial_pos.mpr (by omega))).ne'

theorem graph (K : Type*) [CommRing K] (i : Fin (e+1) × Fin (e+1)) :
    let z := (ordinary K F).point i
    z 2 * R a b e (z 0) (z 1) = z 3 * P (a+b+3*e) (z 0) := by
  have hy := h.le_y i.2
  have hd := h.le_diff i.1 i.2
  change (F.u i : K) * R a b e (F.x i.1 : K) (F.y i.2 : K) =
    (F.v i : K) * P _ (F.x i.1 : K)
  rw [R_natCast _ (by omega) (by omega),P_natCast,← Nat.cast_mul,← Nat.cast_mul,h.cross]

end Valid
end Singmaster.Displacement
