module

public import Pascal.Vinogradov.Residue

/-!
# One step of congruencing with two counts

The first block always consists of the first k positions.
The repeated residue term involves the preceding mean value at the
original length. The distinct residue term uses a shorter interval.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

open Finset

variable {p k s N L M : ℕ}

def defect (k N p : ℕ) : ℝ := (k:ℝ)*k*(2*N)^k/p

theorem pointwise (hp : 0 < p) (hp' : p ≤ N) (a : Fin k → ℕ) :
    ‖trig L a (range N)‖^(2*(k+s)) ≤
      2*(‖blockSum L a (good k N p)‖^2 * ‖trig L a (range N)‖^(2*s)) +
      2*defect k N p ^ 2 * ‖trig L a (range N)‖^(2*s) := by
  let G := blockSum L a (good k N p)
  let B := blockSum L a (bad k N p)
  let F := trig L a (range N)
  have h₁ : ‖F‖^k ≤ ‖G‖+defect k N p := by
    rw [← norm_pow, show F^k=G+B from split_sum _ _ _ _]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (block_bad a hp hp'))
  have h₂ := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) h₁ 2
  have h₃ : (‖F‖^k)^2 ≤ 2*‖G‖^2+2*defect k N p ^ 2 := by
    linarith only [h₂, sq_nonneg (‖G‖-defect k N p)]
  rw [Nat.mul_add, Nat.mul_comm 2 k, pow_add, pow_mul]
  apply (mul_le_mul_of_nonneg_right h₃ (pow_nonneg (norm_nonneg _) _)).trans_eq
  rw [add_mul, mul_assoc]


theorem vmvt_step (hp : 0 < p) (hp' : p ≤ N)
    (hh : ∀ ξ < p, mixed (good k N p) s (residue N p ξ) ≤ M) :
    (J k (k+s) N : ℝ) ≤ 2*(p:ℝ)^(2*s)*M + 2*defect k N p ^ 2 * J k s N := by
  let L := (k+s)*N^k+1
  have hN := hp.trans_le hp'
  have hL : (k+s)*N^k < L := Nat.lt_succ_self _
  have hs : s*N^k < L := (Nat.mul_le_mul_right _ (Nat.le_add_left s k)).trans_lt hL
  have ht : 0 < (L:ℝ)^k := by exact_mod_cast (Nat.pow_pos (Nat.succ_pos _) : 0 < L^k)
  apply le_of_mul_le_mul_left _ ht
  rw [← mean_eq _ _ hN hL]
  apply (sum_le_sum (s := tuples k L) (fun a _ => pointwise hp hp' a)).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mean_eq _ _ hN hs]
  apply (add_le_add (mul_le_mul_of_nonneg_left (residue_step hp hN hL hh)
    (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans_eq
  ring

end Singmaster.Vinogradov
