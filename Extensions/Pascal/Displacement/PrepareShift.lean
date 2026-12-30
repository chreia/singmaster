module

public import Pascal.Displacement.Prepare
public import Pascal.MixedDecoder.Coordinates
public import Wide.Polarization.Signs.Labels
public import Wide.FixedWide.Lift

/-!
# Integer shifts for the four-coordinate chart

The signed input sums have at most five terms. The target argument
absorbs the factor five before taking powers. At helpers the same
factor fits in one additional power of the common height base.
-/

@[expose] public section
noncomputable section

namespace Singmaster.Displacement

open Products
open FixedWide (Inputs)
open Polarization (Signs)

variable {a b x y e q r g H : ℕ} {κ : Type} {A : κ → Inputs 0 → ℤ}

def signed (A : κ → Inputs 0 → ℤ) (F : Rows e) (i : Fin (e+1) × Fin (e+1)) (k : κ) : ℤ :=
  ∑ j, A k j * MixedDecoder.input ((ordinary ℤ F).point i) j

theorem signed_congruent (A : κ → Inputs 0 → ℤ) {F G : Rows e}
    (i : Fin (e+1) × Fin (e+1)) (k : κ)
    (hh : ∀ j, (ordinary ℤ G).point i j ≡ (ordinary ℤ F).point i j [ZMOD (q:ℤ)]) :
    signed A G i k ≡ signed A F i k [ZMOD (q:ℤ)] := by
  apply FixedWide.sum_modEq
  intro j
  apply (Int.ModEq.refl _).mul
  cases j with
  | inl => exact Int.ModEq.refl _
  | inr j => exact hh j

theorem signed_le (hA : Signs A) (F : Rows e) (i : Fin (e+1) × Fin (e+1)) (k : κ)
    (hh : ∀ j, ((ordinary ℤ F).point i j).natAbs+1 ≤ H) :
    (signed A F i k).natAbs+1 ≤ 5*H := by
  have hl (j : Inputs 0) :
      (MixedDecoder.input ((ordinary ℤ F).point i) j).natAbs ≤ H-1 := by
    rcases j with j|j
    · exact Nat.zero_le _
    · rw [MixedDecoder.input_apply]
      have := hh j
      omega
  have hu := hA.natAbs_sum k _ hl
  rw [show Fintype.card (Inputs 0) = 5 by simp [Inputs]] at hu
  unfold signed
  have := hh 0
  omega

theorem signed_target (h : Directions.Shift a b x y) (f : Frame a b x e r)
    (hg : 2 ≤ g) (hr : 7*g ≤ r) (hA : Signs A) (i : Fin (e+1) × Fin (e+1)) (k : κ) :
    ((signed A (target a b x y e) i k).natAbs+1)^g ≤ W a b y := by
  have hy : 20 ≤ y := by
    have := f.long
    have := f.ample
    have := h.range.2
    omega
  have he := f.positive
  have he' : 0 < 3*e := by omega
  have hp : 4*y ≤ (4*y)^(3*e) := Nat.le_self_pow he'.ne' _
  obtain ⟨hx,hy',hu,hv⟩ := target_bounds h f.le f.ample he i
  have hl : (signed A (target a b x y e) i k).natAbs+1 ≤ 5*(4*y)^(3*e) := by
    apply signed_le hA
    intro j
    rw [ordinary_point,Int.natAbs_natCast]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact hx.trans hp
    · exact hy'.trans hp
    · exact hu
    · exact hv
  have hq : 6*e*g ≤ a+b := by
    have hv' := (Nat.mul_le_mul_left e (show 6*g ≤ r-2 by omega)).trans f.extra
    exact le_trans (le_of_eq (by ring : 6*e*g = e*(6*g))) hv'
  have hm : 5*(4*y)^(3*e) ≤ y^(6*e) := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow he'.ne' _))
    rw [← mul_pow,show 6*e = 2*(3*e) by omega,pow_mul y 2,sq]
    exact Nat.pow_le_pow_left (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hy) _
  apply (Nat.pow_le_pow_left (hl.trans hm) g).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by omega) hq).trans (W_lower a b y)

end Singmaster.Displacement
