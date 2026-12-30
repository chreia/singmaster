module

public import Pascal.Transport.Junction

/-!
# One enlargement of a mask box
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

abbrev ExpansionIndex (J ν m M : ℕ) := Alphabet J ν m × Symbol M

variable {J ν m M d H E : ℕ} {L : Line J ν d}

def initial (i : ExpansionIndex J ν m M) : Mask := i.1.2.val
def product (i : ExpansionIndex J ν m M) : Mask := i.1.2.val * i.2.val
def terminal (i : ExpansionIndex J ν m M) : Mask := i.2.val

@[simp] theorem card_alphabet (J ν m : ℕ) :
    Fintype.card (Alphabet J ν m) = J*ν*m^4 := by
  simp [Alphabet, Node]

@[simp] theorem card_expansionIndex (J ν m M : ℕ) :
    Fintype.card (ExpansionIndex J ν m M) = J*ν*m^4*M^4 := by
  rw [Fintype.card_prod, card_alphabet, card_symbol]

def productPerm (J ν m M : ℕ) : Equiv.Perm (ExpansionIndex J ν m M) :=
  fiberPerm fun g => leftPerm M g.2.val

theorem mismatch_product (J ν : ℕ) (hm : m ≤ M) :
    mismatch (productPerm J ν m M) product terminal ≤
      Fintype.card (Alphabet J ν m) * (8*m*M^3) := by
  apply mismatch_fiberPerm_le
  intro g
  exact (mismatch_left M (bounded_of_mem_box g.2.property)).trans (edgeLoss_radius hm)

def expansion (L : Line J ν d) (m M : ℕ) :
    Layer (ExpansionIndex J ν m M) (ExpansionIndex J ν m M) (d^10) :=
  (Layer.blocks (Nat.pow_pos (L 0).positive)
    (fun i : Symbol M => expandLayer L m i)).finish (productPerm J ν m M)

def expandError (J ν m M b E : ℕ) :=
  M^4 * (10 * moveError J ν m (10*M) b E) + J*ν*m^4 * (8*m*M^3) * b

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [Module.Finite K U] {F : Mask → U →ₗ[K] V}

theorem expansion_cost (hc : LineCost F L M H E) (hm : m ≤ M) :
    Cost F initial terminal (expansion L m M) (H^10)
      (expandError J ν m M (finrank K U) E) := by
  have hd : d ≤ H := (hc 1 false 0 (by simp)).height.1
  have h := Cost.blocks (A := initial) (B := product)
    (R := fun i : Symbol M => expandLayer L m i)
    (F := F) (E := 10 * moveError J ν m (10*M) (finrank K U) E)
    (Nat.pow_pos (L 0).positive) (Nat.pow_le_pow_left hd 10)
    (fun i => expandLayer_cost hc m i)
  have hs := h.finish (productPerm J ν m M) terminal
  have hp := mismatch_product J ν hm
  rw [card_alphabet] at hp
  apply hs.mono le_rfl
  rw [card_symbol]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hp)

end Singmaster.Transport
