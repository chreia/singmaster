module

public import Schedule.WidthBridge
public import Schedule.TowerOne

/-!
# A uniform bound by a single power of two
-/

@[expose] public section

namespace Singmaster.Numerals

def boundAt (n : ℕ) : ℕ := Nat.pow 2 (Nat.pow 10 n)

/-- A concrete witness for the catalogue theorem. -/
def bound : ℕ := boundAt 250

private theorem boundAt_eq (n : ℕ) : boundAt n = 2^(10^n : ℕ) := rfl

theorem bound_eq : bound = 2^(10^250 : ℕ) := boundAt_eq 250

private theorem as_bound {x : ℕ} (n : ℕ) (h : x ≤ Tower.E 1 (10^n)) :
    x ≤ boundAt n := h

theorem bound_all (t : ℕ) : (countedPairs t).ncard ≤ bound :=
  as_bound 250 (Tower.one Numeric.interior_pair_gap_poly (fun _ => le_rfl) (by decide)
    Setup.verified_width t)

end Singmaster.Numerals

#print axioms Singmaster.Numerals.bound
#print axioms Singmaster.Numerals.bound_all
