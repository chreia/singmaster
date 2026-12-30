module

public import Pascal.Contact.Degree
public import Mathlib.Algebra.Field.ZMod

/-!
# Polynomial rings for two pairs of Witt slots
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {I : Type*}

def indexWeight (θ : I → ℕ) (i : I →₀ ℕ) : ℕ :=
  i.sum (fun s e => θ s * e)

abbrev Increment := Slot ⊕ Slot
abbrev Jet (R : Type*) [CommRing R] := MvPolynomial Increment R

def slotWeight (p : ℕ) : Point ℕ := point 1 1 p p

def incrementWeight (p : ℕ) : Increment → ℕ :=
  Sum.elim (slotWeight p) (slotWeight p)

def jetWeight (p : ℕ) (i : Increment →₀ ℕ) : ℕ := indexWeight (incrementWeight p) i

end Singmaster.Contact
