module

public import Pascal.Decoder.Integral

/-!
# Decoding for two binomial representations

The exact row cutoffs, retained common divisor and per-block degree are
uniform in the prime. The same rows decode the selected Taylor coefficient
on the target grid and give agreement on every helper grid.
-/

@[expose] public section

namespace Singmaster.Decoder

open Majority
open Contact.Elimination (contactBudget)

variable {p g n₁ n₂ m₁ m₂ r s N k t J c D L : ℕ} [Fact p.Prime]
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def ordinaryScale (D : ℕ) : ℕ := 20 * Pair.totalBudget contactBudget D

def blockCost (D : ℕ) : ℕ :=
  4 * Pair.totalBudget contactBudget D + 2 * (D + 382) + 8

theorem ordinaryScale_pos (D : ℕ) : 0 < ordinaryScale D := by
  have := Pair.totalBudget_lower contactBudget D
  unfold ordinaryScale
  omega

theorem slack_of_budget (b : Budget N k t J c (D + 382))
    (hc : blockCost D ≤ c) (hL : ordinaryScale D ≤ L) :
    Slack t J D (Pair.totalBudget contactBudget D) c L := by
  have := b.order_le
  exact ⟨hL, hc, by omega, by omega⟩

/-- General finite supersets of the two required row sets are allowed. -/
theorem exists_window
    (h : Left g n₁ m₁) (H : Left g n₂ m₂) (hr : r ≤ m₁) (hs : s ≤ m₂)
    (hm : 1000 ≤ m₁+r) (hM : m₁+r ≤ m₂+s)
    (hlarge : 250000 * contactBudget ≤ m₂+s)
    (hp : Grid.transferThreshold contactBudget (m₁+r) (m₂+s) n₁ n₂ < p)
    (hfar : ¬ ∃ w, NearLine (2000 * contactBudget) m₂ n₁ n₂ w)
    (hD : 3 * contactBudget ≤ D + 135)
    (b : Budget (Fintype.card ι) k t J c (D + 382))
    (hc : blockCost D ≤ c) (hL : ordinaryScale D ≤ L)
    {r₁ r₂ : Products.Exp4 → Prop} [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
    (h₁ : ∀ i, firstRows (Fintype.card ι) t (D + 382) (m₁+r) (m₂+s) L i → r₁ i)
    (h₂ : ∀ i, secondRows (Fintype.card ι) t c (m₁+r) (m₂+s) L i → r₂ i) :
    ∃ V : ((Fin (r+1) × Fin (s+1)) × Products.Jet J) → RowIndex r₁ r₂ → Pool ι (ZMod p),
      ∀ i, Decodes k J (m₁+r) (m₂+s) (exponent (Fintype.card ι) k t J (D + 382))
        (c * t * p) (targetLift h H hr hs (ZMod p) p) i (V i) := by
  obtain ⟨f, g', hab, he⟩ := Pair.exists_window h H hr hs hm hM hlarge hp hfar hD
  have hp₀ : 4 * (m₁+r) * (m₂+s) < p := (max_lt_iff.mp (max_lt_iff.mp hp).1).1
  have hp₁ : m₂+s < p := (Nat.le_mul_of_pos_left _ (show 0 < 4 * (m₁+r) by omega)).trans_lt hp₀
  have hx := target_separated (K := ZMod p) h hr (show r < p by omega)
  have hy := target_separated (K := ZMod p) H hs (show s < p by omega)
  have hfit := Products.weights4_fits
    (show Fintype.card (Fin (r+1)) ≤ m₁+r by rw [Fintype.card_fin]; have := h.1.1; omega)
    (show Fintype.card (Fin (s+1)) ≤ m₂+s by rw [Fintype.card_fin]; have := H.1.1; omega)
    ((ordinaryScale_pos D).trans_le hL)
  refine exists_decoder b (slack_of_budget b hc hL) (by omega) (by omega) hab
    (targetLift h H hr hs (ZMod p) p) hx hy hfit ?_ h₁ h₂
  intro i
  rw [targetLift, wEval_center]
  exact he i.1 i.2

end Singmaster.Decoder
