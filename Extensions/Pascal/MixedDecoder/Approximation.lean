module

public import Pascal.MixedDecoder.Agreement

/-!
# A simultaneous approximation using only the first divisor

The expansions use the degree and divisibility part of the pair.
The graph relation enters only when comparing the results at a center.
-/

@[expose] public section

namespace Singmaster.Decoder.Frame

open Majority Contact Graph Pair MvPolynomial
open Products (scale4 weights4)

variable {K R : Type} [Field K] [CommRing R]
variable {m L c D U J t α β γ : ℕ}
variable (F : Frame K R m m L)
variable [Fact F.c.p.Prime] [CharP K F.c.p] {a b : Jet K}

theorem mixed_high (hm : 0 < m)
    (h : MixedPair.Paired F.c.p m α β γ D U a b) (t : ℕ) :
    Expand F.c ((D + 382) * t * scale4 m m L +
      (t * (U + U) * scale4 m m L + 2 * (t * U) * (m * m)))
      ((4 + 4 * (t * U)) * F.c.p) ((D + 382) * t) (F.w (b ^ t)) := by
  obtain ⟨H, hb, hH⟩ := h.quotient hm
  have h₁ := F.first_product.power ((D + 382) * t)
  have h₂ := F.expand (Fact.out : F.c.p.Prime).pos ((Controlled.of_width hH).power t)
  rw [hb, mul_pow, ← pow_mul, map_mul, map_pow]
  simpa only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] using h₁.times h₂

/-- A pair of approximations with room reserved for a reciprocal of
Witt degree Jp. The common factor is restored only on the high side. -/
theorem mixed_approximate (hm : 0 < m)
    (h : MixedPair.Paired F.c.p m α β γ D U a b) (s : Slack t J D U c L) :
    ∃ A H : R, let B := F.c.q ^ ((D + 382) * t - 2 * J) * H
      let w := (4 + 4 * (t * U)) * F.c.p + 2 * J * F.c.p
      F.w (amplify t J a b) - A ∈ F.c.I ^ (2 * J + 1) ∧
      F.w (b ^ t) - B ∈ F.c.I ^ (2 * J + 1) ∧
      F.c.ord.bound (lowCost t J c (D + 382) * scale4 m m L) A ∧
      F.c.ord.bound (c * t * scale4 m m L) B ∧
      F.c.ord.bound (c * t * scale4 m m L) H ∧
      F.c.wit.bound w A ∧ F.c.wit.bound w B ∧ F.c.wit.bound w H := by
  have hl := F.expand (Fact.out : F.c.p.Prime).pos (controlled_amplify h.1 h.2.1 t J)
  obtain ⟨A, hA, ho, hw⟩ := hl.truncate (2 * J)
  obtain ⟨H, hH, ho', hw'⟩ := (F.mixed_high hm h t).truncate (2 * J)
  have hq := F.q_weight
  have hd := s.high_row m m
  refine ⟨A, H, by simpa using hA, hH, F.c.ord.mono ho (s.low_row m m), ?_,
    F.c.ord.mono ho' ((Nat.le_add_left _ _).trans hd), hw, ?_, hw'⟩
  · refine F.c.ord.mono (F.c.ord.times (F.c.ord.power hq.1 _) ho') ?_
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _).trans hd
  · simpa using F.c.wit.times (F.c.wit.power hq.2 ((D + 382) * t - 2 * J)) hw'

end Singmaster.Decoder.Frame
