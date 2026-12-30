import Main
import Results.Numbers
import Results.SparseTail
import Results.Geometry
import Pascal.Numeric.Subpower
import Pascal.Direction.Bounded
import Pascal.Direction.Line
import Pascal.Direction.Extrema

/-!
# Multiplicities and collisions of binomial coefficients

All counts below use the solution set of the catalogue theorem.
-/

namespace Singmaster

open Filter FibFamily

theorem bound_all_entries (t : ℕ) :
    (solutions t).Finite ∧ (solutions t).ncard ≤ Numerals.Tower.E 3 1000000000 :=
  ⟨solutions_finite _,three_bound t⟩

theorem eight_at_3003 : (solutions 3003).ncard = 8 :=
  exact_3003

theorem first_eight_at_3003 : IsLeast {t : ℕ | 8 ≤ (solutions t).ncard} 3003 :=
  first_eight

theorem occurrence_frequencies {B X : ℕ} (h : 2^(15 * 7^B) ≤ X) :
    B + 4 ≤ {t : ℕ | t ≤ X ∧ 6 ≤ (solutions t).ncard}.ncard :=
  six_count_power h

theorem eventual_six_or_eight :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (solutions t).ncard ≤ 6 ∨ (solutions t).ncard = 8 :=
  Affine.eventual_six_or_eight full_sparse

theorem finite_seven : {t : ℕ | (solutions t).ncard = 7}.Finite :=
  Affine.finite_seven full_sparse

theorem central_five :
    ∃ T : ℕ, ∀ m : ℕ, T ≤ (2*m).choose m → (solutions ((2*m).choose m)).ncard ≤ 5 := by
  obtain ⟨T,h⟩ := Affine.eventual_central_five full_sparse
  refine ⟨max 2 T, ?_⟩
  intro m hm
  have hp : 0 < m := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at hm
    have := le_trans (le_max_left _ _) hm
    simp at this
  exact h _ (le_trans (le_max_right _ _) hm) ⟨m,⟨hp,by omega,rfl⟩,le_rfl⟩

theorem multiplicity_limits :
    liminf (fun t => (solutions t).ncard) atTop = 2 ∧
    (limsup (fun t => (solutions t).ncard) atTop = 6 ∨
      limsup (fun t => (solutions t).ncard) atTop = 8) :=
  Affine.extrema full_sparse

theorem bounded_displacements (D : ℕ) :
    ∃ T : ℕ, ∀ {t N M n m : ℕ}, T ≤ t → Left t N M → Left t n m → M < m →
      N-n+(m-M) ≤ D → N = n+1 ∧ m = M+1 ∧ ∃! i : ℕ, 0 < i ∧ N = row i ∧
        M = column i ∧ n = row i-1 ∧ m = column i+1 ∧ t = value i :=
  Directions.bounded_left Directions.three_directions D

end Singmaster

#print axioms Singmaster.bound_all_entries
#print axioms Singmaster.eight_at_3003
#print axioms Singmaster.first_eight_at_3003
#print axioms Singmaster.occurrence_frequencies
#print axioms Singmaster.eventual_six_or_eight
#print axioms Singmaster.finite_seven
#print axioms Singmaster.central_five
#print axioms Singmaster.multiplicity_limits
#print axioms Singmaster.bounded_displacements
