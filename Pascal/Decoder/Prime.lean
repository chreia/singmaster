module

public import Pascal.Decoder.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Choosing a prime after fixing the transport

The decoder may be chosen beyond both an integral denominator bound
and an arbitrary lower bound on the logarithm of the characteristic.
-/

@[expose] public section

namespace Singmaster.Decoder

variable {σ : Products.Plan} {t n m n' m' : ℕ}
variable {h : Left t n m} {h' : Left t n' m'}

theorem Available.large (a : Available σ h h') (B : ℕ) (r : ℝ) :
    ∃ p : ℕ, ∃ hp : p.Prime, B < p ∧ r < Real.log p ∧
      let _ : Fact p.Prime := ⟨hp⟩
      ∃ Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m', PlannedBundle σ h h' Φ := by
  obtain ⟨p₀,hp₀⟩ := a.at_prime
  obtain ⟨b,hb⟩ := exists_nat_gt (Real.exp r)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max (max p₀ B + 1) b)
  have hp₁ := max_le_iff.mp hp
  have hp₂ := max_le_iff.mp ((Nat.succ_le_iff.mp hp₁.1).le)
  let _ : Fact p.Prime := ⟨hprime⟩
  refine ⟨p,hprime,by omega,?_,hp₀ p (by omega)⟩
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mpr
    (hb.trans_le (Nat.cast_le.mpr hp₁.2))

end Singmaster.Decoder
