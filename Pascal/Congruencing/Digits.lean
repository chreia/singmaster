module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.ModEq

/-!
# Missing digits of the power sums

The jth power sum is prescribed modulo p^j. Recording its remaining
digits modulo p^k has cost p^(k-j), independently for every j.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Finset

variable {p k n m : ℕ}

/-- Quotient after removing the prescribed low digits from a residue. -/
def upper (p : ℕ) (j : Fin k) (n : ℕ) : ℕ :=
  n % (p^k) / (p^(j.val+1))

theorem upper_lt (hp : 0 < p) (j : Fin k) (n : ℕ) :
    upper p j n < p^(k-(j.val+1)) := by
  rw [upper,Nat.div_lt_iff_lt_mul (Nat.pow_pos hp),← pow_add,Nat.sub_add_cancel j.isLt]
  exact Nat.mod_lt _ (Nat.pow_pos hp)

theorem complete (j : Fin k) (hl : n ≡ m [MOD p^(j.val+1)])
    (hu : upper p j n = upper p j m) : n ≡ m [MOD p^k] := by
  have hd := pow_dvd_pow p (show j.val+1 ≤ k from j.isLt)
  have ht : n % (p^k) % (p^(j.val+1)) = m % (p^k) % (p^(j.val+1)) := by
    rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd]
    exact hl
  unfold upper at hu
  change n % (p^k) = m % (p^k)
  exact (Nat.mod_add_div _ (p^(j.val+1))).symm.trans
    ((congrArg₂ (· + ·) ht (congrArg (p^(j.val+1) * ·) hu)).trans (Nat.mod_add_div _ _))

theorem upper_sum (k : ℕ) :
    ∑ j : Fin k, (k - (j.val+1)) = k*k - (k*(k+1)/2) := by
  have ht : ∑ j : Fin k, (j.val+1) = k*(k+1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j+1)]
    have h := sum_range_succ' (fun j : ℕ => j) k
    rw [sum_range_id, Nat.add_sub_cancel, Nat.add_zero, Nat.mul_comm] at h
    exact h.symm
  rw [sum_tsub_distrib _ (fun j _ => j.isLt), ht, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rfl

theorem upper_image (hp : 0 < p) {α : Type*} (s : Finset α) (f : α → Fin k → ℕ) :
    (s.image (fun a j => upper p j (f a j))).card ≤ p^(k*k - (k*(k+1)/2)) := by
  let t := Fintype.piFinset (fun j : Fin k => range (p^(k-(j.val+1))))
  have ht : t.card = p^(k*k - (k*(k+1)/2)) := by
    simp only [t, Fintype.card_piFinset, card_range]
    rw [prod_pow_eq_pow_sum, upper_sum]
  refine (card_le_card ?_).trans_eq ht
  intro z hz
  obtain ⟨a, _, rfl⟩ := mem_image.mp hz
  exact Fintype.mem_piFinset.mpr fun j => mem_range.mpr (upper_lt hp j _)

end Singmaster.Vinogradov
