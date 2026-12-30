module

public import Pascal.Transport.Layer

/-!
# One simultaneous row bound in both directions
-/

@[expose] public section

namespace Singmaster.Transport

open Matrix Finset

variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
  {n m d e : ℕ}

def RowBound (R : Matrix β α ℤ) (n : ℕ) : Prop :=
  ∀ i, ∑ j, (R i j).natAbs ≤ n

omit [Fintype γ] in
theorem RowBound.mul {R : Matrix β α ℤ} {S : Matrix γ β ℤ}
    (hS : RowBound S m) (hR : RowBound R n) : RowBound (S*R) (n*m) := by
  intro i
  calc
    _ ≤ ∑ j, ∑ k, (S i k).natAbs * (R k j).natAbs := by
      apply sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      simpa only [Int.natAbs_mul] using Int.natAbs_sum_le univ (fun k => S i k * R k j)
    _ = ∑ k, (S i k).natAbs * ∑ j, (R k j).natAbs := by
      rw [sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ k, (S i k).natAbs * n :=
      sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hR k)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Nat.mul_comm n m]
      exact Nat.mul_le_mul_right _ (hS i)

omit [Fintype β] in
theorem row_shuffle [DecidableEq β] (σ : α ≃ β) :
    RowBound (Layer.shuffle σ) 1 := by
  classical
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [sum_eq_single j]
  · simp
  · intro k _ hne
    simp [hne]
  · simp

omit [Fintype β] in
theorem row_blocks [DecidableEq ι] {R : ι → Matrix β α ℤ} (h : ∀ i, RowBound (R i) n) :
    RowBound (blockDiagonal R) n := by
  rintro ⟨i,k⟩
  rw [Fintype.sum_prod_type_right, sum_eq_single k]
  · simpa only [blockDiagonal_apply_eq] using h k i
  · intro l _ hl
    simp [blockDiagonal_apply_ne _ _ _ (Ne.symm hl)]
  · simp

namespace Layer

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι]

/-- The bound n controls the single denominator and the absolute row sums
of both integer numerator matrices. A family may use this same pair. -/
def Height (R : Layer α β d) (n : ℕ) : Prop :=
  d ≤ n ∧ RowBound R.num n ∧ RowBound R.back n

theorem Height.mono {R : Layer α β d} (hr : Height R n) (hn : n ≤ m) : Height R m :=
  ⟨hr.1.trans hn, fun i => (hr.2.1 i).trans hn, fun i => (hr.2.2 i).trans hn⟩

theorem Height.reverse {R : Layer α β d} (hr : Height R n) : Height R.reverse n :=
  ⟨hr.1,hr.2.2,hr.2.1⟩

theorem Height.follow {R : Layer α β d} {S : Layer β γ e} (hr : Height R n)
    (hs : Height S m) : Height (R.follow S) (n*m) :=
  ⟨Nat.mul_le_mul hr.1 hs.1, hs.2.1.mul hr.2.1, by
    rw [Nat.mul_comm n m]
    exact hr.2.2.mul hs.2.2⟩

theorem height_perm (σ : α ≃ β) : Height (perm σ) 1 :=
  ⟨le_rfl, row_shuffle σ, row_shuffle σ.symm⟩

theorem height_identity : Height (identity α) 1 := height_perm _

theorem height_blocks (hd : 0 < d) (hn : d ≤ n) {R : ι → Layer α β d}
    (hr : ∀ i, Height (R i) n) : Height (blocks hd R) n :=
  ⟨hn, row_blocks (fun i => (hr i).2.1), row_blocks (fun i => (hr i).2.2)⟩

theorem Height.repeated (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Layer α β d}
    (hr : Height R n) : Height (Layer.repeated ι R) n :=
  height_blocks _ hr.1 (fun _ => hr)

end Layer
end Singmaster.Transport
