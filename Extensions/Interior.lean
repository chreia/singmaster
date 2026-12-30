import Range
import Pascal.Classification.Main
import Results.Interior
import Schedule.TowerLogTwo

/-!
# Rigidity and an explicit double exponential bound
-/

namespace Singmaster

open FibFamily

theorem double_bound (t : ℕ) :
    (solutions t).Finite ∧ (solutions t).ncard ≤ Numerals.Tower.E 2 (10^250) :=
  ⟨solutions_finite _,Numerals.Tower.two (fun _ => le_rfl) (by decide) Numerals.Setup.verified_width t⟩

theorem large_shifts :
    ∃ R A : ℕ, 0 < A ∧ ∀ ⦃a b x y : ℕ⦄, 0 < a → 0 < b → Directions.Shift a b x y →
      R ≤ a+b → x ≤ (a+b)^A :=
  MixedDecoder.bound

theorem short_collisions :
    ∃ A T : ℕ, 0 < A ∧ ∀ ⦃t N M n m : ℕ⦄, T ≤ t → Left t N M → Left t n m →
      M < m → (N-n+(m-M))^A < m →
      N = n+1 ∧ m = M+1 ∧ ∃! i : ℕ, 0 < i ∧ N = row i ∧
        M = column i ∧ n = row i-1 ∧ m = column i+1 ∧ t = value i :=
  Directions.short_displacements

theorem interior_collisions (C : ℕ) :
    ∃ T : ℕ, ∀ ⦃t N M n m : ℕ⦄, T ≤ t → Left t N M → Left t n m →
      M < m → N ≤ M^C →
      N = n+1 ∧ m = M+1 ∧ ∃! i : ℕ, 0 < i ∧ N = row i ∧
        M = column i ∧ n = row i-1 ∧ m = column i+1 ∧ t = value i :=
  Directions.interior_rigidity C

theorem variable_power_collisions :
    ∃ A T : ℕ, 0 < A ∧ ∀ ⦃C t N M n m : ℕ⦄, 0 < C → T ≤ t →
      Left t N M → Left t n m → M < m → Numeric.subpowerThreshold C A ≤ M → N ≤ M^C →
      N = n+1 ∧ m = M+1 ∧ ∃! i : ℕ, 0 < i ∧ N = row i ∧
        M = column i ∧ n = row i-1 ∧ m = column i+1 ∧ t = value i := by
  obtain ⟨A,T,hA,s⟩ := Directions.short_displacements
  exact ⟨A,T,hA,fun _ _ _ _ _ _ => s.variable hA⟩


open Filter Classification

theorem eventual_eight_iff :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ((solutions t).ncard = 8 ↔
      ∃ i : ℕ, 0 < i ∧ t = value i ∧ ∃ n k : ℕ, Left t n k ∧ 2 ≤ k ∧ k < column i) :=
  Classification.eventual_eight_iff Directions.interior_rigidity full_sparse

theorem eventual_unique_eight (C : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ((solutions t).ncard = 8 ↔
      ∃! i : ℕ, 0 < i ∧ t = value i ∧
        ∃! p : ℕ × ℕ, Left t p.1 p.2 ∧ 2 ≤ p.2 ∧ p.2 < column i ∧ p.2^C < p.1) :=
  Classification.eventual_unique_eight Directions.interior_rigidity full_sparse C

theorem eventual_fibonacci :
    ∃ I : ℕ, ∀ i : ℕ, I ≤ i →
      (solutions (value i)).ncard = 6 ∨ (solutions (value i)).ncard = 8 :=
  Classification.eventual_fibonacci full_sparse

theorem eventual_fibonacci_iff :
    ∃ I : ℕ, ∀ i : ℕ, I ≤ i →
      ((solutions (value i)).ncard = 8 ↔ Extra i) ∧
      ((solutions (value i)).ncard = 6 ↔ ¬ Extra i) :=
  Classification.eventual_fibonacci_iff Directions.interior_rigidity full_sparse

theorem limsup_eight_iff_infinite :
    limsup (fun t => (solutions t).ncard) atTop = 8 ↔ {i : ℕ | Extra i}.Infinite :=
  Classification.limsup_eight_iff_infinite Directions.interior_rigidity full_sparse

theorem limsup_six_iff :
    limsup (fun t => (solutions t).ncard) atTop = 6 ↔ {i : ℕ | Extra i}.Finite :=
  Classification.limsup_six_iff Directions.interior_rigidity full_sparse

theorem limsup_fibonacci :
    limsup (fun i => (solutions (value i)).ncard) atTop =
      limsup (fun t => (solutions t).ncard) atTop :=
  Classification.limsup_fibonacci Directions.interior_rigidity full_sparse

theorem eventual_spacing :
    ∃ T : ℕ, ∀ ⦃t u : ℕ⦄, T ≤ t → t < u →
      (solutions t).ncard = 8 → (solutions u).ncard = 8 → t^2 < u :=
  Classification.eventual_spacing Directions.interior_rigidity full_sparse

theorem eventual_count_upper :
    ∃ T : ℕ, ∀ ⦃B X : ℕ⦄, X ≤ 2^(4*6^B) →
      {t : ℕ | T ≤ t ∧ t < X ∧ (solutions t).ncard = 8}.ncard ≤ B :=
  Classification.eventual_count_upper Directions.interior_rigidity full_sparse

end Singmaster

#print axioms Singmaster.double_bound
#print axioms Singmaster.large_shifts
#print axioms Singmaster.short_collisions
#print axioms Singmaster.interior_collisions
#print axioms Singmaster.variable_power_collisions
#print axioms Singmaster.eventual_eight_iff
#print axioms Singmaster.eventual_unique_eight
#print axioms Singmaster.eventual_fibonacci
#print axioms Singmaster.eventual_fibonacci_iff
#print axioms Singmaster.limsup_eight_iff_infinite
#print axioms Singmaster.limsup_six_iff
#print axioms Singmaster.limsup_fibonacci
#print axioms Singmaster.eventual_spacing
#print axioms Singmaster.eventual_count_upper
