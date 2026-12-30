module

public import Pascal.Vinogradov.Step
public import Pascal.Vinogradov.Arithmetic
public import Pascal.Vinogradov.Prime
public import Pascal.Congruencing.Mixed

/-!
# Induction for the power-sum mean value

There is one fixed block of k coordinates and one prime per induction step.
The estimate uses only finite sums and natural congruences.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

open Finset Real

variable {k t s N : ℕ}

theorem J_triv (k s N : ℕ) : (J k s N:ℝ) ≤ (N:ℝ)^(2*s) := by
  have h : J k s N ≤ N^(2*s) := by
    unfold J
    apply (card_filter_le _ _).trans
    rw [card_product, card_tuples, ← Nat.pow_add, Nat.two_mul]
  exact_mod_cast h

private theorem short_gain (hk : 1 ≤ k) (hN : 0 < N) (hs : N ≤ k^k) (t : ℕ) :
    (N:ℝ)^gain k t ≤ coefficient k t := by
  have hn : (N:ℝ) ≤ 2^(k*k) := by
    exact_mod_cast hs.trans (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have h : gain k t ≤ ((k*k : ℕ) : ℝ) :=
    (gain_bounds hk t).2.trans (Nat.cast_le.mpr (K_le_square _))
  apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1:ℝ) ≤ N) h).trans
  rw [Real.rpow_natCast]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _).trans
  rw [← pow_mul, show k*k*(k*k)=k^4 by ring]
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by positivity))

def statement (k t N : ℕ) : Prop :=
  (J k (t*k) N:ℝ) * (N:ℝ)^gain k t ≤ coefficient k t * (N:ℝ)^(2*(t*k))


private theorem long_step (hk : 100 ≤ k) (hN : k^k < N)
    (ih : ∀ M, 0 < M → statement k t M) : statement k (t+1) N := by
  obtain ⟨p,hp,hkp,hpN,h₁,h₂⟩ := choose_prime hk hN
  let M := N/p+2
  let s := t*k
  have : Fact p.Prime := ⟨hp⟩
  have hk' : 1 ≤ k := by omega
  have hn := hp.pos.trans_le hpN
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hM' : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M from Nat.succ_pos _)
  have h₁' : (N:ℝ) ≤ (p:ℝ)^k := by exact_mod_cast h₁
  have h₂' : (p:ℝ)^k ≤ 2^k*N := by exact_mod_cast h₂
  obtain ⟨hm,hm'⟩ := shorten_interval hp.pos hpN
  obtain ⟨ha,hb⟩ := gain_transfer (t := t) hk' hN' hp' hM'.le h₁' hm
  have hv := vmvt_step (s := s) hp.pos hpN (fun ξ hξ => mixed_good hkp h₁ hξ)
  push_cast at hv
  have hu := step_distinct (zero_le_one.trans hp') hN'.le (Nat.cast_nonneg _)
    hM'.le (coefficient_pos k t).le h₂' hm' hb (ih M (Nat.succ_pos _))
  have hw := step_repeated (k := k) (zero_lt_one.trans_le hp') hN'.le (Nat.cast_nonneg _)
    (coefficient_pos k t).le ha (ih N hn)
  rw [statement, Nat.succ_mul, Nat.add_comm (t*k)]
  apply (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (N:ℝ)^gain k (t+1))).trans
  rw [add_mul]
  apply (add_le_add hu hw).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (coefficient_step hk' t) (by positivity)


theorem recurrence (hk : 100 ≤ k) (t N : ℕ) (hN : 0 < N) : statement k t N := by
  induction t generalizing N with
  | zero =>
    have h : 1 ≤ coefficient k 0 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    unfold statement
    rw [gain, pow_zero, sub_self, mul_zero, Real.rpow_zero, mul_one]
    exact (J_triv _ _ _).trans (le_mul_of_one_le_left (by positivity) h)
  | succ t ih =>
    rcases le_or_gt N (k^k) with hs|hl
    · exact (mul_le_mul (J_triv _ _ _) (short_gain (by omega) hN hs (t+1))
        (by positivity) (by positivity)).trans_eq (mul_comm _ _)
    exact long_step hk hl ih

end Singmaster.Vinogradov
