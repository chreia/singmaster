module

public import Pascal.Packet.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Normalized ranks and logarithmic sizes

These estimates convert integer rank bounds and the uniform dimension
ratio into the real budgets for the cut inequalities.
-/

@[expose] public section

namespace Singmaster.Packet

open Real Fintype

variable {p N A L W q : ℕ} [Fact p.Prime]

theorem ambient_log (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A) :
    log (card (Ambient p N)) ≤ log (card (Small p A)) + log (dimConst L W) := by
  have hh := ambient_ratio hq hN hA
  have hc := (Nat.pos_of_mul_pos_right (card_pos.trans_le hh))
  have ha : (0 : ℝ) < card (Small p A) := by exact_mod_cast card_pos
  have hv : (0 : ℝ) < card (Ambient p N) := by exact_mod_cast card_pos
  have hd : (0 : ℝ) < dimConst L W := by exact_mod_cast hc
  rw [add_comm, ← log_mul hd.ne' ha.ne']
  exact log_le_log hv (by exact_mod_cast hh)

theorem normalized_exp {z r E d : ℕ} {x : ℝ}
    (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A)
    (hr : z*r ≤ E*(d*card (Allowed p N A)))
    (hz : 0 < z) (he : ↑(E*dimConst L W) * exp x ≤ (z : ℝ)) :
    (r : ℝ) ≤ ↑(d*card (Small p A)) * exp (-x) := by
  have hr' : (z : ℝ)*r ≤ ↑(E*dimConst L W) * ↑(d*card (Small p A)) := by
    exact_mod_cast normalized_rank hq hN hA hr
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < z by exact_mod_cast hz)
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hr' (exp_pos _).le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem normalized_dyadic {u v r E d : ℕ} {x : ℝ}
    (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A)
    (hr : 2^u*r ≤ E*(d*card (Allowed p N A)))
    (he : E*dimConst L W ≤ 2^v) (hv : v ≤ u) (hx : 3/2*x ≤ (u:ℝ)-v) :
    (r : ℝ) ≤ ↑(d*card (Small p A)) * exp (-x) := by
  apply normalized_exp hq hN hA hr (by positivity)
  have hl : 2/3 ≤ log 2 := by
    have h := log_le_log (by norm_num) (show (2:ℝ)⁻¹ ≤ (14/15:ℝ)^10 by norm_num)
    rw [log_inv, log_pow] at h
    norm_num at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 14/15)]
  have he' : (↑(E*dimConst L W) : ℝ) ≤ 2^v := by exact_mod_cast he
  have hx' : x ≤ ↑(u-v : ℕ)*log 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    rw [Nat.cast_sub hv]
    linarith
  apply (mul_le_mul he' (exp_le_exp.mpr hx') (exp_pos _).le (by positivity)).trans
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2), ← pow_add,
    Nat.add_sub_of_le hv, Nat.cast_pow, Nat.cast_ofNat]

end Singmaster.Packet

