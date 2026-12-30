module

public import Schedule.WidthBridge
public import Schedule.TowerThree

@[expose] public section

namespace Singmaster

theorem three_bound (t : ℕ) : (countedPairs t).ncard ≤ Numerals.Tower.E 3 1000000000 :=
  Numerals.Tower.three Numerals.Setup.verified_width t

end Singmaster

#print axioms Singmaster.three_bound
