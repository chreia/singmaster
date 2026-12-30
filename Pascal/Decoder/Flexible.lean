module

public import Pascal.Decoder.Window
public import Pascal.Products.Estimates

/-!
# Decoding with a supplied pair

This version takes only the pair on the chosen target window. It uses
the row predicates occurring in the ordinary height bounds.
-/

@[expose] public section

namespace Singmaster.Decoder

open Products (targetRow)
open Majority (Budget exponent)

variable {p g n₁ n₂ m₁ m₂ r s k t J c D U L : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] [CharP K p]
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem exists_of_paired
    (h : Left g n₁ m₁) (H : Left g n₂ m₂) (hr : r ≤ m₁) (hs : s ≤ m₂)
    (hp : max r s < p) (b : Budget (Fintype.card ι) k t J c (D + 382))
    (hc : 4 * U + 2 * (D + 382) + 8 ≤ c) (hL : 20 * U ≤ L) (hL₀ : 0 < L)
    {f f' : Contact.Jet K} (hff : Pair.Paired p (m₁+r) (m₂+s) D U f f')
    (hne : ∀ (i : Fin (r+1)) (j : Fin (s+1)),
      Graph.centerMap p (RingHom.id K) (targetRow h hr i) (targetRow H hs j) 0 f ≠ 0)
    [Fintype (Subtype (Products.firstRows (m₁+r) (m₂+s) L (Fintype.card ι) t (D + 382)))]
    [Fintype (Subtype (Products.secondRows (m₁+r) (m₂+s) L (Fintype.card ι) t c))] :
    ∃ V : ((Fin (r+1) × Fin (s+1)) × Products.Jet J) →
        Products.Probe (m₁+r) (m₂+s) L (Fintype.card ι) t c (D + 382) → Pool ι K,
      ∀ i, Decodes k J (m₁+r) (m₂+s) (exponent (Fintype.card ι) k t J (D + 382))
        (c * t * p) (targetLift h H hr hs K p) i (V i) := by
  have hr' : 0 < m₁ := h.1.1
  have hs' : 0 < m₂ := H.1.1
  have hx := target_separated (K := K) h hr (max_lt_iff.mp hp).1
  have hy := target_separated (K := K) H hs (max_lt_iff.mp hp).2
  have hfit := Products.weights4_fits
    (show Fintype.card (Fin (r+1)) ≤ m₁+r by rw [Fintype.card_fin]; omega)
    (show Fintype.card (Fin (s+1)) ≤ m₂+s by rw [Fintype.card_fin]; omega) hL₀
  have hsl : Slack t J D U c L := by
    have := b.order_le
    exact ⟨hL, hc, by omega, by omega⟩
  refine exists_decoder b hsl (by omega) (by omega) hff
    (targetLift h H hr hs K p) hx hy hfit ?_ (fun _ h => h) (fun _ h => h)
  intro i
  rw [targetLift, wEval_center]
  exact hne i.1 i.2

end Singmaster.Decoder
