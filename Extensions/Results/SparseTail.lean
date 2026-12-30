import Main
import Results.Sparse
import FixedBridge
import Columns.Falling
import Coded.Bound
import Wide.Polarization.Witt.Main

/-!
# Uniqueness in the sparse region

The fixed-column and growing-column comparisons combine with the
bounded strips to give one nontrivial sparse column at most.
-/

namespace Singmaster

theorem fixed_columns : Affine.FixedPairs :=
  Affine.fixedPairs_of_integralTangents Affine.integralTangents

theorem fixed_falling_columns {k m : ℕ} (hk : 2 ≤ k) (hkm : k < m) :
    {t : ℕ | ∃ n N : ℕ, k ≤ n ∧ m ≤ N ∧ n.descFactorial k = t ∧ N.descFactorial m = t}.Finite :=
  Affine.Column.finite_falling_values Affine.integralTangents hk hkm

theorem unique_large_sparse :
    ∃ D : ℕ, ∀ t : ℕ, (sparsePairs t D).card ≤ 1 :=
  Affine.unique_sparse Numerals.Setup.sparse

theorem graded_extension : Growing.ExtensionBound := by
  intro ι β _ _ _ _ _ _ A d q _ hMom hq hd
  exact Polarization.Witt.extension hMom hq hd

theorem fixed_wide : Affine.FixedWide :=
  Growing.fixed_wide_of_extension graded_extension

theorem fixed_sparse : Affine.FixedSparse :=
  Affine.fixed_split.mpr ⟨fixed_columns, fixed_wide⟩

theorem full_sparse : Affine.FullSparse :=
  Affine.full_of_fixed Numerals.Setup.sparse fixed_sparse

theorem eventual_eight :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → (solutions t).ncard ≤ 8 :=
  Affine.eventual_eight_of_full Numeric.interior full_sparse

end Singmaster

#print axioms Singmaster.fixed_columns
#print axioms Singmaster.fixed_falling_columns
#print axioms Singmaster.unique_large_sparse
#print axioms Singmaster.full_sparse
#print axioms Singmaster.eventual_eight
