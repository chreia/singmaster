module

public import Pascal.Congruencing.Main
public import Pascal.Congruencing.Blocks
public import Pascal.Congruencing.Shift

/-!
# Bound for the mixed power sum mean value

There are at most N^k choices for the first k entries. For each choice,
the congruences restrict the second block to permutations and a choice of
upper digits. The remaining entries contribute a shorter mean value.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Finset
variable {k s N p ξ : ℕ} [Fact p.Prime]

theorem mixed_factorial (hk : k < p) (hN : N ≤ p^k) (hξ : ξ < p) :
    mixed (good k N p) s (residue N p ξ) ≤
      N^k * (k.factorial * p^(k*k-K k)) * J k s (N/p + 2) := by
  classical
  let F := fun x : Fin k → ℕ => (tuples k N).filter fun y =>
    (Function.Injective fun i => y i % p) ∧ ∀ j : Fin k,
      (∑ i, (x i + (p-ξ))^(j.val+1)) ≡
        (∑ i, (y i + (p-ξ))^(j.val+1)) [MOD p^(j.val+1)]
  have hF (x) : (F x).card ≤ k.factorial * p^(k*k-K k) :=
    tuples_bound_factorial hk hN (p-ξ) x
  have hG : (good k N p).card ≤ N^k :=
    (card_filter_le _ _).trans_eq (card_tuples _ _)
  refine (mixed_le_pairs (good k N p) (residue N p ξ) F hF ?_).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hG) (residual_le k s N hξ))
  intro x _ y hy u hu v hv h
  obtain ⟨hyt,hyi⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hyt,hyi,selected_congruent hξ hu hv h⟩

theorem mixed_good (hk : k < p) (hN : N ≤ p^k) (hξ : ξ < p) :
    mixed (good k N p) s (residue N p ξ) ≤
      N^k * (k^k * p^(k*k-K k)) * J k s (N/p + 2) :=
  (mixed_factorial hk hN hξ).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow k))))

theorem mixed_bound (hk : k < p) (hN : N ≤ p^k) (hξ : ξ < p) :
    mixed ((tuples k N).filter (fun x => Function.Injective (fun i => x i % p)))
      s ((range N).filter (fun x => x % p = ξ)) ≤
      N^k * (k^k * p^(k*k-K k)) * J k s (N/p + 2) := by
  have he : (tuples k N).filter (fun x => Function.Injective (fun i => x i % p)) =
      good k N p := by
    ext y
    simp only [good, distinct, mem_filter]
  rw [he]
  exact mixed_good hk hN hξ

end Singmaster.Vinogradov
