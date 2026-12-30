import Curves.Siegel
import Pascal.Direction.Finiteness
import Pascal.Direction.Equal

namespace Singmaster.Directions

theorem three_directions : ThreeDirections := by
  intro k K _ _ _ _ _ x y G r hx hg hG hr hspec
  exact finite hx hg hG hr hspec

theorem unequal_shifts {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ M : ℕ, ∀ x y : ℕ, Shift a b x y → x ≤ M :=
  unequal_bound three_directions ha hb hab

end Singmaster.Directions

#print axioms Singmaster.Directions.three_directions
#print axioms Singmaster.Directions.unequal_shifts
#print axioms Singmaster.Directions.equal_bound_choose
