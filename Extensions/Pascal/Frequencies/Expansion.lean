module

public import Pascal.Frequencies.Sparse
public import Pascal.Frequencies.Columns

/-!
# Finite expansions for values occurring four times

The lower bound loses the excess positions, central corrections and
integer endpoint errors. The upper bound loses only the omitted tail.
All bounds here hold for every natural cutoff.
-/

@[expose] public section
namespace Singmaster.Frequencies

open Finset

variable {D B : ℕ}

theorem SparseAt.column_bounds (h : SparseAt D B) (X r : ℕ) :
    columns X r ≤ exactly 4 X + (Nat.log2 X-1) + 2*budget D B X ∧
    total X ≤ columns X r + (Nat.log2 X-1)*column X (r+1) :=
  ⟨(columns_le_total X r).trans (h.exactly_four X).2,total_le_columns X r⟩

theorem SparseAt.root_bounds (h : SparseAt D B) (X r : ℕ) :
    roots X r ≤ exactly 4 X + (Nat.log2 X-1) + 2*budget D B X + r*r ∧
    total X ≤ roots X r + (Nat.log2 X-1)*root X (r+1) := by
  obtain ⟨hl,hu⟩ := h.column_bounds X r
  exact ⟨(roots_le_columns X r).trans (Nat.add_le_add_right hl _),
    hu.trans (Nat.add_le_add (columns_le_roots X r)
      (Nat.mul_le_mul_left _ (column_le (Nat.succ_pos _) X)))⟩

/-- The exact count is sandwiched between a finite root sum minus a
polynomial in the binary logarithm and the same sum plus a tail bound. -/
theorem integer_expansion (hs : Affine.FullSparse) :
    ∃ D B : ℕ, ∀ X r : ℕ,
      roots X r ≤ exactly 4 X + (Nat.log2 X-1) + 2*budget D B X + r*r ∧
      exactly 4 X ≤ roots X r + (Nat.log2 X-1)*root X (r+1) := by
  obtain ⟨D,B,h⟩ := full_sparse.mp hs
  refine ⟨D,B,fun X r => ?_⟩
  obtain ⟨hl,hu⟩ := h.root_bounds X r
  exact ⟨hl,(h.exactly_four X).1.trans hu⟩

theorem budget_le (D B X : ℕ) :
    Nat.log2 X-1 + 2*budget D B X ≤ (1+2*B)*Nat.log2 X + 2*(Nat.log2 X)^(D+1) := by
  have hb : budget D B X ≤ Nat.log2 X * (B + Nat.log2 X ^ D) :=
    Nat.mul_le_mul (Nat.sub_le _ _)
      (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have he : (1+2*B)*Nat.log2 X + 2*(Nat.log2 X)^(D+1) =
      Nat.log2 X + 2 * (Nat.log2 X * (B + Nat.log2 X ^ D)) := by
    rw [pow_succ', Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 B,
      Nat.mul_comm B, Nat.mul_add (Nat.log2 X), Nat.mul_add 2, Nat.add_assoc]
  rw [he]
  exact Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left _ hb)

theorem exact_le_at_least (X : ℕ) : exactly 4 X ≤ atLeast 4 X := by
  rw [split_count]
  exact Nat.le_add_right ..

theorem at_least_le_total (X : ℕ) : atLeast 4 X ≤ total X := by
  rw [total_identity]
  omega

end Singmaster.Frequencies
