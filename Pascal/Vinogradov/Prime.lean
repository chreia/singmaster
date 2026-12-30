module

public import Pascal.Vinogradov.Basic
public import Mathlib.NumberTheory.Bertrand

/-!
# A prime at the kth root scale
-/

@[expose] public section

namespace Singmaster.Vinogradov

variable {k N : ℕ}

theorem choose_prime (hk : 100 ≤ k) (hN : k^k < N) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ≤ N ∧ N ≤ p^k ∧ p^k ≤ 2^k*N := by
  have hk' : k ≠ 0 := by omega
  have hex : ∃ b, N < (b+1)^k :=
    ⟨N,(Nat.lt_succ_self N).trans_le (Nat.le_self_pow hk' _)⟩
  let b := Nat.find hex
  have hb : N < (b+1)^k := Nat.find_spec hex
  have hbk : k ≤ b := by
    by_contra! h
    exact (Nat.pow_le_pow_left h k).not_gt (hN.trans hb)
  have hu : b^k ≤ N := by
    have h : ¬ N < (b-1+1)^k := Nat.find_min hex (show b-1 < b by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ b), not_lt] at h
  obtain ⟨p,hp,hl,hh⟩ := Nat.bertrand b (by omega)
  refine ⟨p,hp,hbk.trans_lt hl,?_,hb.le.trans (Nat.pow_le_pow_left hl k),?_⟩
  · exact hh.trans ((Nat.mul_le_mul_right b (by omega : 2 ≤ b)).trans
      ((Nat.pow_two b).ge.trans ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ k)).trans hu)))
  apply (Nat.pow_le_pow_left hh k).trans
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ hu

end Singmaster.Vinogradov
