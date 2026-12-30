module

public import Schedule.WidthBridge
public import Schedule.Count
public import Pascal.Cubic.Square

/-!
# A uniform bound by a single power of two
-/

@[expose] public section

namespace Singmaster.Numerals

def boundAt (n : ℕ) : ℕ := Nat.pow 2 (Nat.pow 10 n)

/-- A concrete witness for the catalogue theorem. -/
def bound : ℕ := boundAt 98

private theorem boundAt_eq (n : ℕ) : boundAt n = 2^(10^n : ℕ) := rfl

theorem bound_eq : bound = 2^(10^98 : ℕ) := boundAt_eq 98

private theorem finish {x k v n : ℕ} (hx : x ≤ 2^k + 2*(2^v+2))
    (hk : k+3 ≤ 10^n) (hv : v+3 ≤ 10^n) : x ≤ boundAt n := by
  have ha : 2^k ≤ 2^(10^n-3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 2^v ≤ 2^(10^n-3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < 2^(10^n-3) := by positivity
  rw [boundAt_eq, show 10^n = (10^n-3)+3 from (Nat.sub_add_cancel (by omega)).symm,
    Nat.pow_add]
  omega

theorem bound_at {t v n : ℕ}
    (hsq : ((leftPairs t).filter fun p => p.1 ≤ p.2^2).card ≤ 2^v+2)
    (hk : (1203*2^306)*((21+2)*11)+3 ≤ 10^n) (hv : v+3 ≤ 10^n) :
    (countedPairs t).ncard ≤ boundAt n := by
  have hA : Contact.Elimination.contactBudget ≤ 684 := by decide
  have hd : 3*Contact.Elimination.contactBudget ≤ 1917+135 := by decide
  have hU : Pair.totalBudget Contact.Elimination.contactBudget 1917 = 6866 := by decide
  obtain ⟨W,Z,z,bad⟩ := Direct.fixed.tuned (fun _ => le_rfl) Setup.verified_width
  exact finish (Direct.combined (hU.symm ▸ Direct.compatible Direct.fixed) hd z bad
    (α := 21) (1203*2^306) (by decide +kernel) (by decide +kernel)
    Numeric.interior_pair_gap_poly (Direct.fixed.floor hA) t hsq) hk hv

theorem bound_of_square {t : ℕ}
    (hsq : ((leftPairs t).filter fun p => p.1 ≤ p.2^2).card ≤ 2^100000000) :
    (countedPairs t).ncard ≤ boundAt 98 :=
  bound_at (n := 98) (hsq.trans (Nat.le_add_right _ _)) (by decide +kernel) (by decide +kernel)

theorem bound_all (t : ℕ) : (countedPairs t).ncard ≤ bound :=
  bound_of_square (Cubic.square t)

end Singmaster.Numerals

#print axioms Singmaster.Numerals.bound
#print axioms Singmaster.Numerals.bound_all
