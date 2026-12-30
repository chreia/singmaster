module

public import Pascal.Transport.Cost
public import Pascal.Transport.Repair

/-!
# One horizontal move with interpolation offsets

The input and output permutations are inverse. A multiple of the
simulation modulus acts as the identity on the entire repeated alphabet.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

abbrev Node (J ν : ℕ) := Fin J × Fin ν
abbrev Alphabet (J ν m : ℕ) := Node J ν × Symbol m
abbrev Line (J ν d : ℕ) := ℤ → Layer (Node J ν) (Node J ν) d

variable {J ν m d a H E r q : ℕ}

def lineList (J ν : ℕ) (g : Mask) (b : Bool) (t : ℤ) (i : Node J ν) : Mask :=
  g * axis b ((i.1.val : ℤ)+t)

def repeatedList (J ν m : ℕ) (u : Mask) (i : Alphabet J ν m) : Mask :=
  i.2.val * u

def offsetList (J ν m : ℕ) (u : Mask) (b : Bool) (t : ℤ) (i : Alphabet J ν m) : Mask :=
  lineList J ν (i.2.val*u) b t i.1

def matchNodes (J ν m : ℕ) (u : Mask) (b : Bool) : Equiv.Perm (Alphabet J ν m) :=
  fiberPerm fun i => offsetPerm m u b i.1.val

theorem mismatch_nodes {u : Mask} (hu : Bounded a u) (J ν m : ℕ) (b : Bool) (t : ℤ) :
    mismatch (matchNodes J ν m u b) (offsetList J ν m u b t)
      (repeatedList J ν m (u * axis b t)) ≤ J*ν * edgeLoss m J (a*J) := by
  rw [show J*ν = Fintype.card (Node J ν) by simp [Node]]
  apply mismatch_fiberPerm_le
  intro i
  have hj : (i.1.val : ℤ).natAbs ≤ J := by rw [Int.natAbs_natCast]; exact i.1.isLt.le
  simpa only [offsetList, lineList, repeatedList, mul_assoc] using!
    mismatch_offset hu b hj m t

def movement (L : Line J ν d) (m : ℕ) (u : Mask) (b : Bool) (t : ℤ) :
    Layer (Alphabet J ν m) (Alphabet J ν m) d :=
  (Layer.repeated (Symbol m) (L t)).bordered (matchNodes J ν m u b).symm
    (matchNodes J ν m u b)

def Neutral (q : ℕ) (L : Line J ν d) : Prop :=
  ∀ t : ℤ, (q : ℤ) ∣ t → Layer.Compatible q (Layer.identity _) (L t)

theorem movement_neutral {L : Line J ν d} (hL : Neutral q L)
    (m : ℕ) (u : Mask) (b : Bool) {t : ℤ} (ht : (q : ℤ) ∣ t) :
    Layer.Compatible q (Layer.identity _) (movement L m u b t) := by
  have h := Layer.Compatible.identity_of_blocks (R := fun _ : Symbol m => L t)
    (L t).positive (fun _ => hL t ht)
  exact h.bordered_identity (matchNodes J ν m u b).symm

def moveError (J ν m a b E : ℕ) := 2 * (J*ν * edgeLoss m J (a*J) * b) + m^4 * E

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Uniform input supplied by the elementary line interpolation theorem. -/
def LineCost (F : Mask → U →ₗ[K] V) (L : Line J ν d) (r H E : ℕ) : Prop :=
  ∀ g b t, t.natAbs ≤ r → Cost F (lineList J ν g b 0) (lineList J ν g b t) (L t) H E

variable [Module.Finite K U] {F : Mask → U →ₗ[K] V} {L : Line J ν d}

theorem movement_cost (hc : LineCost F L r H E) {u : Mask} (hu : Bounded a u)
    (m : ℕ) (b : Bool) {t : ℤ} (ht : t.natAbs ≤ r) :
    Cost F (repeatedList J ν m u) (repeatedList J ν m (u * axis b t))
      (movement L m u b t) H (moveError J ν m a (finrank K U) E) := by
  have hd := (hc u b t ht).height.1
  have h₀ : Cost F (offsetList J ν m u b 0) (offsetList J ν m u b t)
      (Layer.repeated (Symbol m) (L t)) H (Fintype.card (Symbol m)*E) :=
    Cost.blocks (L t).positive hd (R := fun _ : Symbol m => L t)
      (fun i => hc (i.val*u) b t ht)
  have h₁ := h₀.bordered (matchNodes J ν m u b).symm (matchNodes J ν m u b)
    (repeatedList J ν m u) (repeatedList J ν m (u * axis b t))
  apply h₁.mono le_rfl
  rw [mismatch_symm, card_symbol]
  have hi := mismatch_nodes hu J ν m b 0
  rw [axis_zero, mul_one] at hi
  have he := Nat.mul_le_mul_right (finrank K U) hi
  have he' := Nat.mul_le_mul_right (finrank K U) (mismatch_nodes hu J ν m b t)
  unfold moveError
  omega

end Singmaster.Transport
