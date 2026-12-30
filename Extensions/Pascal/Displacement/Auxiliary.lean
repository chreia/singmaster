module

public import Pascal.Displacement.Target
public import Mathlib.Data.ZMod.Basic

/-!
# Simultaneous auxiliary centers for the mixed products

Lift the row arguments into two disjoint intervals of length q.
Multiplying both lifted products by the same positive inverse of the
common divisor modulo q keeps the mixed graph exact over the integers.
-/

@[expose] public section

namespace Singmaster.Displacement

open Products

variable {a b e x y q t : ℕ}

def scalar (q t : ℕ) := positiveLift q ((t : ZMod q)⁻¹).val

theorem scalar_spec (hq : 0 < q) (hc : q.Coprime t) :
    0 < scalar q t ∧ scalar q t ≤ q ∧ scalar q t * t ≡ 1 [MOD q] := by
  refine ⟨positiveLift_pos hq _,positiveLift_le hq _,?_⟩
  apply ((positiveLift_modEq q _).mul_right t).trans
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
  exact ZMod.val_inv_mul hc.symm

def auxiliary (a b x y e q : ℕ) : Rows e :=
  let M := a+b+3*e
  let F := target a b x y e
  let X := fun i => liftAbove q M (F.x i)
  let Y := fun j => liftAbove q (2*M+q) (F.y j)
  let u := scalar q (W a b y)
  ⟨X,Y,fun i => u*(X i.1).descFactorial M,fun i => u*mixed a b e (X i.1) (Y i.2)⟩

theorem auxiliary_x (a b x y e : ℕ) (hq : 0 < q) (i : Fin (e+1)) :
    let G := auxiliary a b x y e q
    a+b+3*e < G.x i ∧ G.x i ≤ a+b+3*e+q ∧ G.x i ≡ (target a b x y e).x i [MOD q] :=
  ⟨lt_liftAbove _ _ _,liftAbove_le hq _ _,liftAbove_modEq hq _ _⟩

theorem auxiliary_y (a b x y e : ℕ) (hq : 0 < q) (j : Fin (e+1)) :
    let G := auxiliary a b x y e q
    2*(a+b+3*e)+q < G.y j ∧ G.y j ≤ 2*(a+b+3*e)+2*q ∧
      G.y j ≡ (target a b x y e).y j [MOD q] := by
  refine ⟨lt_liftAbove _ _ _,?_,liftAbove_modEq hq _ _⟩
  rw [show 2*(a+b+3*e)+2*q = 2*(a+b+3*e)+q+q by omega]
  exact liftAbove_le hq _ _

theorem auxiliary_valid (a b x y : ℕ) (hq : e < q) :
    Valid a b e (auxiliary a b x y e q) := by
  let G := auxiliary a b x y e q
  have hp : 0 < q := by omega
  have hs : 0 < scalar q (W a b y) := positiveLift_pos hp _
  have h₁ (i : Fin (e+1)) : a+b+3*e ≤ G.x i := (auxiliary_x a b x y e hp i).1.le
  have h₂ (j : Fin (e+1)) : b+e+(a+e) ≤ G.y j := by
    have := (auxiliary_y a b x y e hp j).1
    unfold G
    omega
  have h₃ (i j : Fin (e+1)) : G.x i+(b+2*e) ≤ G.y j := by
    have := (auxiliary_x a b x y e hp i).2.1
    have := (auxiliary_y a b x y e hp j).1
    unfold G
    omega
  refine ⟨shifted_injective (n:=y+(a+b)) hq (fun i => (auxiliary_x a b x y e hp i).2.2),
    shifted_injective (n:=x+y+(a+b)+e) hq (fun j => (auxiliary_y a b x y e hp j).2.2),
    h₁,h₂,h₃,fun i => Nat.mul_pos hs (Nat.descFactorial_pos.mpr (h₁ i.1)),?_,?_⟩
  · intro i
    have := h₂ i.2
    have := h₃ i.1 i.2
    change 0 < scalar q (W a b y) * mixed a b e (G.x i.1) (G.y i.2)
    exact Nat.mul_pos hs (Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega))
      (Nat.descFactorial_pos.mpr (by omega)))
  · intro i
    change scalar q (W a b y) * (G.x i.1).descFactorial (a+b+3*e) *
      mixed a b e (G.x i.1) (G.y i.2) = scalar q (W a b y) *
      mixed a b e (G.x i.1) (G.y i.2) * (G.x i.1).descFactorial (a+b+3*e)
    exact mul_right_comm _ _ _

private theorem rescale {u z d : ℕ} (hs : u*t ≡ 1 [MOD q]) (hz : z ≡ t*d [MOD q]) :
    u*z ≡ d [MOD q] := by
  apply (hz.mul_left u).trans
  rw [← mul_assoc]
  simpa only [one_mul] using hs.mul_right d

private theorem mixed_modEq {F G : Rows e} (hF : Valid a b e F) (hG : Valid a b e G)
    (i : Fin (e+1) × Fin (e+1))
    (hx : G.x i.1 ≡ F.x i.1 [MOD q]) (hy : G.y i.2 ≡ F.y i.2 [MOD q]) :
    mixed a b e (G.x i.1) (G.y i.2) ≡ mixed a b e (F.x i.1) (F.y i.2) [MOD q] := by
  have := hF.le_y i.2
  have := hG.le_y i.2
  have := hF.le_diff i.1 i.2
  have := hG.le_diff i.1 i.2
  exact (descFactorial_modEq (by omega) (by omega) (hy.sub_right (by omega) (by omega))).mul
    (descFactorial_modEq (by omega) (by omega) (hy.sub (by omega) (by omega) hx))

theorem auxiliary_congruent (h : Directions.Shift a b x y) (he : e ≤ a+b)
    (hx : 3*(a+b) ≤ x) (hq : e < q) (hc : q.Coprime (W a b y))
    (i : Fin (e+1) × Fin (e+1)) (j : Fin 4) :
    (ordinary ℤ (auxiliary a b x y e q)).point i j ≡
      (ordinary ℤ (target a b x y e)).point i j [ZMOD (q:ℤ)] := by
  have hp : 0 < q := by omega
  have hs := (scalar_spec hp hc).2.2
  have hF := target_valid h he hx
  have hG := auxiliary_valid a b x y hq
  have hX := (auxiliary_x a b x y e hp i.1).2.2
  have hY := (auxiliary_y a b x y e hp i.2).2.2
  rw [ordinary_point,ordinary_point,Int.natCast_modEq_iff]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact hX
  · exact hY
  · have hu := descFactorial_modEq (hG.le_x i.1) (hF.le_x i.1) hX
    rw [(target_u a b x y e i).1] at hu
    exact rescale hs hu
  · have hv := mixed_modEq hF hG i hX hY
    rw [(target_v h i).1] at hv
    exact rescale hs hv

end Singmaster.Displacement
