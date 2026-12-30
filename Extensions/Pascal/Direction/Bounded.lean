module

public import Pascal.Direction.Finiteness
public import Pascal.Direction.Equal
public import Pascal.Examples.Adjacent

/-!
# Bounded displacements

A single bound on the lower index excludes all nonadjacent displacements
in a finite range. The bound on the ratio of the factorial arguments
transfers the conclusion to a threshold on the common entry.
-/

@[expose] public section

namespace Singmaster.Directions

open Finset FibFamily

variable {a b x y : ℕ}

/-- A positive decrease of the left column forces an increase of the row. -/
theorem Shift.row_pos (hs : Shift a b x y) (hb : 0 < b) : 0 < a := by
  by_contra! ha
  have hu := hs.upper hb
  rw [show a = 0 by omega,zero_add,pow_zero,one_mul] at hu
  exact hu.not_ge (Nat.pow_le_pow_left hs.range.2 b)

/-- Uniformity in both displacement coordinates follows by taking the maximum
of the finitely many thresholds. -/
theorem bounded_unit (h : ThreeDirections) (D : ℕ) :
    ∃ X : ℕ, ∀ {a b x y : ℕ}, 0 < a → 0 < b → a+b ≤ D → X ≤ x →
      Shift a b x y → a = 1 ∧ b = 1 := by
  have fixed (a b : ℕ) :
      ∃ M : ℕ, ∀ x y : ℕ, 0 < a → 0 < b → M ≤ x → Shift a b x y → a = 1 ∧ b = 1 := by
    by_cases hu : 0 < a ∧ 0 < b ∧ a ≠ b
    · obtain ⟨M,hM⟩ := unequal_bound h hu.1 hu.2.1 hu.2.2
      exact ⟨M+1,fun x y _ _ hx hs => False.elim ((hM x y hs).not_gt hx)⟩
    refine ⟨6*a^2,?_⟩
    intro x y ha hb hx hs
    have he : a = b := by by_contra hn; exact hu ⟨ha,hb,hn⟩
    subst b
    by_cases ha' : a = 1
    · exact ⟨ha',ha'⟩
    obtain ⟨t,h₁,h₂⟩ := hs
    have hl := equal_bound_six (by omega) h₁ h₂
    omega
  choose M hM using fixed
  let r := range (D+1)
  refine ⟨r.sup (fun a => r.sup (M a)),?_⟩
  intro a b x y ha hb hD hx hs
  apply hM a b x y ha hb _ hs
  apply le_trans _ hx
  exact le_sup_of_le (f := fun a => r.sup (M a)) (show a ∈ r from mem_range.mpr (by omega))
    (le_sup (f := M a) (show b ∈ r from mem_range.mpr (by omega)))

/-- A bounded displacement at a sufficiently large column belongs to a unique
positive member of the Fibonacci family. -/
theorem bounded_shift (h : ThreeDirections) (D : ℕ) :
    ∃ X : ℕ, ∀ {a b x y : ℕ}, 0 < a → 0 < b → a+b ≤ D → X ≤ x → Shift a b x y →
      a = 1 ∧ b = 1 ∧ ∃! i : ℕ, 0 < i ∧ x+y+a = row i ∧ x-b = column i ∧
        x+y = row i-1 ∧ x = column i+1 ∧ (x+y).choose x = value i := by
  obtain ⟨X,hX⟩ := bounded_unit h D
  refine ⟨X,?_⟩
  intro a b x y ha hb hD hx hs
  obtain ⟨rfl,rfl⟩ := hX ha hb hD hx hs
  obtain ⟨t,h₁,h₂⟩ := hs
  have hk := h₂.1.1
  have he : (x+y+1).choose (x-1) = (x+y+1-1).choose (x-1+1) := by
    rw [Nat.add_sub_cancel,Nat.sub_add_cancel (show 1 ≤ x by omega),h₁.1.2.2,h₂.1.2.2]
  obtain ⟨i,⟨hr,hc⟩,hi⟩ := classify_unique h₂.1.2.1 he
  have hp : 0 < i := by
    by_contra! h0
    rw [show i = 0 by omega,show column 0 = 0 by decide] at hc
    omega
  refine ⟨rfl,rfl,i,⟨hp,hr,hc,by omega,by omega,?_⟩,?_⟩
  · rw [value,← hr,← hc,h₁.1.2.2,h₂.1.2.2]
  · exact fun j hj => hi j ⟨hj.2.1,hj.2.2.1⟩

private theorem column_large {D X : ℕ} (hs : Shift a b x y) (hb : 0 < b) (hD : a+b ≤ D)
    (ht : 2^(X+2^D*X) ≤ (x+y).choose x) : X ≤ x := by
  by_contra! hx
  have hp : 0 < x := hb.trans hs.range.1
  have hxr : (0:ℝ) < x := by exact_mod_cast hp
  have hy : y ≤ 2^a*x := by exact_mod_cast (div_le_iff₀ hxr).mp (hs.bounded hb).2
  have hu := hy.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show a ≤ D by omega)) hx.le)
  exact (Nat.choose_lt_two_pow (x+y) x (by omega)).not_ge
    ((Nat.pow_le_pow_right (by decide) (Nat.add_le_add hx.le hu)).trans ht)

/-- With the entry large, column order and a bounded total displacement
suffice to recover both adjacent positions and their unique parameter. -/
theorem bounded_left (h : ThreeDirections) (D : ℕ) :
    ∃ T : ℕ, ∀ {t N M n m : ℕ}, T ≤ t → Left t N M → Left t n m → M < m →
      N-n+(m-M) ≤ D → N = n+1 ∧ m = M+1 ∧ ∃! i : ℕ, 0 < i ∧ N = row i ∧
        M = column i ∧ n = row i-1 ∧ m = column i+1 ∧ t = value i := by
  obtain ⟨X,hX⟩ := bounded_shift h D
  refine ⟨2^(X+2^D*X),?_⟩
  intro t N M n m ht h₁ h₂ hm hD
  have hn := Numeric.Carry.row_le h₁ h₂ hm
  have hm' := h₂.1.2.1
  have hs : Shift (N-n) (m-M) m (n-m) := by
    unfold Shift
    rw [Nat.add_sub_of_le hm'.le,Nat.add_sub_of_le hn,Nat.sub_sub_self hm.le]
    exact ⟨t,h₂,h₁⟩
  have hb : 0 < m-M := by omega
  have hx := column_large (X := X) hs hb hD (by rw [Nat.add_sub_of_le hm'.le,h₂.1.2.2]; exact ht)
  obtain ⟨ha,hb',hi⟩ := hX (hs.row_pos hb) hb hD hx hs
  rw [Nat.add_sub_of_le hm'.le,Nat.add_sub_of_le hn,Nat.sub_sub_self hm.le,h₂.1.2.2] at hi
  exact ⟨by omega,by omega,hi⟩

end Singmaster.Directions
