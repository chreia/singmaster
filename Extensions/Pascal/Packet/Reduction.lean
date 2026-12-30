module

public import Pascal.Packet.Group
public import Pascal.Transport.Mask

/-!
# Reduction of integer masks
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Graph Singmaster.Transport

variable (p : ℕ) (K : Type*) [Fact p.Prime] [CommRing K] [CharP K p]

/-- Integer masks act through the coordinatewise integer lift into two slots. -/
def reduceMask : Mask →* Upper p K where
  toFun g := ⟨g.x,g.y,g.z⟩
  map_one' := by apply Upper.ext <;> simp
  map_mul' g h := by apply Upper.ext <;> simp

@[simp] theorem reduce_axis (i : Bool) (t : ℤ) :
    reduceMask p K (Mask.axis i t) = Upper.axis i (t : W p K) := by
  cases i <;> apply Upper.ext <;> simp [reduceMask, Mask.axis, Upper.axis]

@[simp] theorem reduce_central (t : ℤ) :
    reduceMask p K (Mask.central t) = Upper.center (t : W p K) := by
  apply Upper.ext <;> simp [reduceMask, Upper.center]

@[simp] theorem cast_lo (t : ℤ) : (t : W p K).lo = (t : K) :=
  map_intCast W.base t

end Singmaster.Packet

