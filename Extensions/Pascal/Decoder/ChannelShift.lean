module

public import Pascal.Decoder.Channels

/-!
# Translation and vanishing after splitting the channels
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Majority Graph MvPolynomial

variable {K ι : Type} [Field K] [DecidableEq ι]
variable {p J d A : ℕ} [Fact p.Prime] [CharP K p]

abbrev repeatedPoint (ι : Type) (a : Fin 4 → W p K) (v : Channel ι) : W p K := a v.2

theorem inChannels_shift (a : Fin 4 → W p K) (bad : Finset ι) (f : Pool ι K) :
    Packet.shift (repeatedPoint ι a) (blockBad bad) (inChannels f) =
      inChannels (poolShift a bad f) := by
  have he : (Packet.shift (repeatedPoint ι a) (blockBad bad)).comp inChannels =
      inChannels.comp (poolShift a bad) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp
    · rintro ⟨j,s⟩
      rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · simp only [RingHom.comp_apply, inChannels_X, splitVar_base, Packet.shift_base,
          poolShift, eval₂Hom_X', blockBad, repeatedPoint]
        split
        · simp
        · rw [wShift_base]
          simp
      · simp only [RingHom.comp_apply, inChannels_X, splitVar_top, Packet.shift_top,
          poolShift, eval₂Hom_X', blockBad, repeatedPoint]
        split
        · simp
        · rw [wShift_top]
          simp [map_carry]
  exact DFunLike.congr_fun he f

/-- Every excess term is detected on a good channel. -/
theorem inChannels_vanish {a : Fin 4 → W p K} {bad : Finset ι} {f : Pool ι K}
    (h : wProbe a J bad f = 0) (hA : 4 * A ≤ J * p) :
    Packet.High p A (blockBad bad)
      (Packet.shift (repeatedPoint ι a) (blockBad bad) (inChannels f)) := by
  rw [inChannels_shift]
  exact inChannels_high (cut_eq_zero.mp h) hA

/-- The enlargement from bad channels to bad blocks preserves the budget. -/
def failedBlocks (bad : Finset (Channel ι)) : Finset ι := bad.image Prod.fst

theorem failedBlocks_card (bad : Finset (Channel ι)) : (failedBlocks bad).card ≤ bad.card :=
  Finset.card_image_le

theorem failedBlocks_good {bad : Finset (Channel ι)} {v : Channel ι}
    (hv : ¬ blockBad (failedBlocks bad) v) : v ∉ bad :=
  fun h => hv (Finset.mem_image_of_mem Prod.fst h)

end Singmaster.Decoder
