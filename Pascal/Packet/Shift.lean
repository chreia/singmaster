module

public import Pascal.Packet.Group

/-!
# The central coordinates of a family of channels

Boolean false denotes the base slot, true the positive slot.
Translation leaves the bad channels as independent variables.
-/

@[expose] public section

namespace Singmaster.Packet

open MvPolynomial Singmaster.Graph
open Singmaster.Contact (carry)

variable {I K : Type*} [CommRing K] {p A D : ℕ}

/-- A central polynomial with one Witt argument for each channel. -/
abbrev Channels (I K : Type*) [CommRing K] := MvPolynomial (I × Bool) K

/-- A separate degree cutoff on each channel. -/
def Split (p D : ℕ) (F : Channels I K) : Prop :=
  ∀ e ∈ F.support, ∀ i, e (i,false) + p*e (i,true) ≤ D

/-- Each term exceeds the aperture in at least one good channel. -/
def High (p A : ℕ) (bad : I → Prop) (F : Channels I K) : Prop :=
  ∀ e ∈ F.support, ∃ i, ¬bad i ∧ A < e (i,false) + p*e (i,true)

/-- Central Witt translation in one channel. -/
noncomputable def shiftOne (a : W p K) : MvPolynomial Bool K →+* MvPolynomial Bool K :=
  eval₂Hom C fun b => if b then C a.hi + X true + carry p (C a.lo) (X false)
    else C a.lo + X false

@[simp] theorem shiftOne_C (a : W p K) (r : K) : shiftOne a (C r) = C r :=
  eval₂Hom_C _ _ _

@[simp] theorem shiftOne_base (a : W p K) :
    shiftOne a (X false) = C a.lo + X false := by rw [shiftOne, eval₂Hom_X']; rfl

@[simp] theorem shiftOne_top (a : W p K) :
    shiftOne a (X true) = C a.hi + X true + carry p (C a.lo) (X false) := by
  rw [shiftOne, eval₂Hom_X']; rfl

variable (y : I → W p K) (bad : I → Prop) [DecidablePred bad]

/-- A simultaneous translation on all the good channels. -/
noncomputable def shift : Channels I K →+* Channels I K :=
  eval₂Hom C fun t => if bad t.1 then X t else
    rename (Prod.mk t.1) (shiftOne (y t.1) (X t.2))

@[simp] theorem shift_C (r : K) : shift y bad (C r) = C r := eval₂Hom_C _ _ _

theorem shift_base (i : I) :
    shift y bad (X (i,false)) =
      if bad i then X (i,false) else C (y i).lo + X (i,false) := by
  simp only [shift, eval₂Hom_X', shiftOne_base, map_add, rename_C, rename_X]

theorem shift_top (i : I) :
    shift y bad (X (i,true)) = if bad i then X (i,true) else
      C (y i).hi + X (i,true) + carry p (C (y i).lo) (X (i,false)) := by
  simp only [shift, eval₂Hom_X', shiftOne_top, map_add, rename_C, rename_X,
    carry, map_sum, map_neg, map_mul, map_pow, map_natCast]

theorem shift_place (i : I) (F : MvPolynomial Bool K) :
    shift y bad (rename (Prod.mk i) F) =
      rename (Prod.mk i) (if bad i then F else shiftOne (y i) F) := by
  let r := (rename (R := K) (Prod.mk i : Bool → I × Bool)).toRingHom
  by_cases hi : bad i
  · have he : (shift y bad).comp r = r := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [r]
      · intro s
        simp [r,shift,hi]
    rw [ite_eq_left hi]
    exact DFunLike.congr_fun he F
  · have he : (shift y bad).comp r = r.comp (shiftOne (y i)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [r]
      · intro s
        simp [r,shift,hi]
    rw [ite_eq_right hi]
    exact DFunLike.congr_fun he F

end Singmaster.Packet

