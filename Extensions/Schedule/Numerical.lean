module

public import Main
public import Schedule.WidthBridge
public import Schedule.TowerBound
public import Schedule.TowerSplit

/-!
# A power tower bound for every value in Pascal's triangle
-/

@[expose] public section

namespace Singmaster
open Numerals

theorem explicit_count (t : ℕ) : (solutions t).ncard ≤ Setup.cap :=
  Setup.bound_all t

/-- With E₀(n) = n and Eᵢ₊₁(n) = 2^Eᵢ(n), a single absolute upper bound. -/
theorem tower_bound (t : ℕ) : (solutions t).ncard ≤ Tower.E 5 1000000000 :=
  (explicit_count t).trans Tower.cap_le

/-- Split by the binary length of the entry before fixing the interior exponent. -/
theorem four_bound (t : ℕ) : (solutions t).ncard ≤ Tower.E 4 1000000000 :=
  Tower.four Setup.verified_width t

end Singmaster

#print axioms Singmaster.explicit_count
#print axioms Singmaster.tower_bound

#print axioms Singmaster.four_bound
