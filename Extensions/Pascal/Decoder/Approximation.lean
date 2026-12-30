module

public import Pascal.Decoder.Bounds
public import Pascal.Pair.Quotient

/-!
# Low and high powers on the diagonal thickening

The low polynomial and the quotient of the high polynomial are chosen
simultaneously. Their error is in the (2J+1)-st power of the diagonal ideal.
-/

@[expose] public section

namespace Singmaster.Decoder.Frame

open Majority Contact Graph Pair MvPolynomial
open Products (scale4 weights4)

variable {K R : Type*} [Field K] [CommRing R]
variable {m n L c D U J t : ℕ}
variable (F : Frame K R m n L)

theorem q_weight :
    F.c.ord.bound (scale4 m n L) F.c.q ∧ F.c.wit.bound 0 F.c.q := by
  rw [F.div]
  have he : m * weights4 m n L 0 = scale4 m n L := (Nat.mul_assoc _ _ _).symm
  exact ⟨he ▸ F.c.ord.falling (F.base 0).ou m,
    by simpa using F.c.wit.falling (F.base 0).wu m⟩

theorem w_weight {d : ℕ} {f : Jet K} (hf : Weighted (incrementWeight F.c.p) d f) :
    F.c.ord.bound 0 (F.w f) ∧ F.c.wit.bound d (F.w f) := by
  constructor
  · have h : Weighted (fun _ : Increment => 0) 0 f := by
      intro i _
      simp
    refine weighted_map h F.c.ord F.w F.constO fun s => ?_
    rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (F.base i).ox
    · exact F.topO i
  · refine weighted_map hf F.c.wit F.w F.constW fun s => ?_
    rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [weight_base]
      exact (F.base i).wx
    · rw [weight_top]
      exact F.topW i

variable [Fact F.c.p.Prime] [CharP K F.c.p] {a b : Jet K}

theorem high_expand (hm : 0 < m) (hn : 0 < n)
    (h : Paired F.c.p m n D U a b) (t : ℕ) :
    Expand F.c ((D + 382) * t * scale4 m n L +
      (t * (U + U) * scale4 m n L + 2 * (t * U) * (m * n)))
      ((4 + 4 * (t * U)) * F.c.p) ((D + 382) * t) (F.w (b ^ t)) := by
  obtain ⟨H, hb, hH⟩ := h.quotient hm hn
  have h₁ := F.first_product.power ((D + 382) * t)
  have h₂ := F.expand (Fact.out : F.c.p.Prime).pos ((Controlled.of_width hH).power t)
  rw [hb, mul_pow, ← pow_mul, map_mul, map_pow]
  simpa only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] using h₁.times h₂

/-- A pair of approximations with room reserved for a reciprocal of
Witt degree Jp. The common factor is restored only on the high side. -/
theorem approximate (hm : 0 < m) (hn : 0 < n)
    (h : Paired F.c.p m n D U a b) (s : Slack t J D U c L) :
    ∃ A H : R, let B := F.c.q ^ ((D + 382) * t - 2 * J) * H
      let w := (4 + 4 * (t * U)) * F.c.p + 2 * J * F.c.p
      F.w (amplify t J a b) - A ∈ F.c.I ^ (2 * J + 1) ∧
      F.w (b ^ t) - B ∈ F.c.I ^ (2 * J + 1) ∧
      F.c.ord.bound (lowCost t J c (D + 382) * scale4 m n L) A ∧
      F.c.ord.bound (c * t * scale4 m n L) B ∧
      F.c.ord.bound (c * t * scale4 m n L) H ∧
      F.c.wit.bound w A ∧ F.c.wit.bound w B ∧ F.c.wit.bound w H := by
  have hl := F.expand (Fact.out : F.c.p.Prime).pos (controlled_amplify h.1 h.2.1 t J)
  obtain ⟨A, hA, ho, hw⟩ := hl.truncate (2 * J)
  obtain ⟨H, hH, ho', hw'⟩ := (F.high_expand hm hn h t).truncate (2 * J)
  have hq := F.q_weight
  have hd := s.high_row m n
  refine ⟨A, H, by simpa using hA, hH, F.c.ord.mono ho (s.low_row m n), ?_,
    F.c.ord.mono ho' ((Nat.le_add_left _ _).trans hd), hw, ?_, hw'⟩
  · refine F.c.ord.mono (F.c.ord.times (F.c.ord.power hq.1 _) ho') ?_
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _).trans hd
  · simpa using F.c.wit.times (F.c.wit.power hq.2 ((D + 382) * t - 2 * J)) hw'

end Singmaster.Decoder.Frame
