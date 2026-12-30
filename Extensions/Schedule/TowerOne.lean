module

public import Schedule.TowerLogTwo

/-!
# A single exponential bound from a polynomial gap threshold

The fifth-power region costs one direct application of the gap estimate.
For the larger fixed exponent only the bit length of the cutoff enters,
because the overlap argument covers all rows up to that size.
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Products Contact.Elimination Pair Numeric

variable {m D U α : ℕ}

theorem linear_level (hm : 31 ≤ m) (ha : 1 ≤ α) (hα : (1000000*5)^α ≤ 2^m)
    (hgap : ∀ {C t : ℕ}, 0 < C → Nearby.PairGap t C (2^((1000000*C)^α)))
    (h : Limits (parameters D U) (E 2 m))
    (hd : 6*contactBudget+6 ≤ D) (hu : totalBudget contactBudget D ≤ U)
    (hc : WidthCertificate) (t : ℕ) :
    (countedPairs t).ncard ≤ 2^(2^m*((2*α+1)*11)) := by
  let B := E 2 m
  let K := B^(2*α+1)
  have h₁ : 2147483648 ≤ B := calc
    _ = 2^31 := by decide
    _ ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
    _ ≤ 2^(2^m) := Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le
  have hB : 0 < B := Nat.lt_of_lt_of_le (by decide) h₁
  have hbk : B+1 ≤ K := calc
    _ ≤ B+B := Nat.add_le_add_left hB _
    _ = B*2 := (Nat.mul_two _).symm
    _ ≤ B*B := Nat.mul_le_mul_left _ (Nat.le_trans (by decide) h₁)
    _ = B^2 := (Nat.pow_two _).symm
    _ ≤ K := Nat.pow_le_pow_right hB (by omega)
  have hb : (1000000*B)^α*B ≤ K := calc
    _ ≤ (B*B)^α*B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.le_trans (by decide) h₁)) _)
    _ = K := by rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ]
  have hbk' : B ≤ K := (Nat.le_succ _).trans hbk
  have hf : 2^((1000000*5)^α) ≤ K :=
    (show 2^((1000000*5)^α) ≤ B from Nat.pow_le_pow_right (by decide) hα).trans hbk'
  apply (count_of_gap h hd hu hc (h₁.trans hbk') hb hbk t (hgap hB)
    ((Nearby.interior (hgap (by decide : 0 < 5))).trans (Nat.add_le_add_right hf _))).trans_eq
  change ((2^(2^m))^(2*α+1))^11 = _
  rw [← Nat.pow_mul, ← Nat.pow_mul]

theorem round_one {X k Y : ℕ} (h : X ≤ 2^k) (hk : k ≤ Y) : X ≤ E 1 Y :=
  h.trans (Nat.pow_le_pow_right (by decide) hk)

theorem one (hgap : ∀ {C t : ℕ}, 0 < C → Nearby.PairGap t C (2^((1000000*C)^21)))
    (hLoss : ReducedLoss) (hA : contactBudget ≤ 3840000000) (hc : WidthCertificate) (t : ℕ) :
    (countedPairs t).ncard ≤ E 1 (10^250) :=
  round_one (linear_level (m := 806) (α := 21) (by decide) (by decide) (by decide +kernel) hgap
    (compact_at (k := 42) (by decide) (by decide) hLoss hA) le_rfl le_rfl hc t) (by decide +kernel)

#print axioms one

end Singmaster.Numerals.Tower
