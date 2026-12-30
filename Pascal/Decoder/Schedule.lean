module

public import Pascal.Decoder.Extension
public import Pascal.Decoder.Main
public import Pascal.Obstruction
public import Pascal.Products.Schedule

/-!
# A decoder for every sufficiently large characteristic

The threshold is uniform in both the block count and the jet order.
The prescribed excess lengths coincide with the integer ordinary grids.
-/

@[expose] public section

namespace Singmaster.Decoder

open Majority (exponent Budget)
open Products (Probe)

variable {g n₁ n₂ m₁ m₂ r k t J c D U L : ℕ} {h : Left g n₁ m₁} {H : Left g n₂ m₂}
variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem of_window_pairs_field (hw : WindowPairs D U h H) (hm : m₁ ≤ m₂)
    (hc : 4 * U + 2 * (D + 382) + 8 ≤ c) (hL : 20 * U ≤ L) (hL₀ : 0 < L) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ (K : Type) [Field K] [CharP K p] (r : ℕ) (ι : Type) [DecidableEq ι] [Fintype ι] (k t J : ℕ),
    Budget (Fintype.card ι) k t J c (D + 382) →
      let M₁ := m₁ + m₁ / r
      let M₂ := m₂ + m₂ / r
      let N := Fintype.card ι
      let G := targetLift h H (Nat.div_le_self m₁ r) (Nat.div_le_self m₂ r) K p
      ∀ [Fintype (Subtype (Products.firstRows M₁ M₂ L N t (D + 382)))]
        [Fintype (Subtype (Products.secondRows M₁ M₂ L N t c))],
      ∃ V : ((Fin (m₁/r+1) × Fin (m₂/r+1)) × Products.Jet J) →
          Probe M₁ M₂ L N t c (D + 382) → Pool ι K,
        ∀ i, Decodes k J M₁ M₂ (exponent N k t J (D + 382)) (c * t * p) G i (V i) := by
  obtain ⟨p₀, hp₀⟩ := hw
  refine ⟨max p₀ m₂, ?_⟩
  intro p _ hp K _ _ r ι _ _ k t J b M₁ M₂ N G _ _
  have h₁ := Nat.div_le_self m₁ r
  have h₂ := Nat.div_le_self m₂ r
  obtain ⟨f, g', hfg, hn⟩ := hp₀ p ((max_lt_iff.mp hp).1) _ _ h₁ h₂
    (Nat.add_le_add hm (Nat.div_le_div_right hm))
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  exact exists_of_paired h H h₁ h₂ (by omega) b hc hL hL₀ (paired_map φ hfg)
    (fun i j => center_map_ne φ _ _ (hn i j))

theorem of_window_pairs (hw : WindowPairs D U h H) (hm : m₁ ≤ m₂)
    (hc : 4 * U + 2 * (D + 382) + 8 ≤ c) (hL : 20 * U ≤ L) (hL₀ : 0 < L) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ (r : ℕ) (ι : Type) [DecidableEq ι] [Fintype ι] (k t J : ℕ),
    Budget (Fintype.card ι) k t J c (D + 382) →
      let M₁ := m₁ + m₁ / r
      let M₂ := m₂ + m₂ / r
      let N := Fintype.card ι
      let G := targetLift h H (Nat.div_le_self m₁ r) (Nat.div_le_self m₂ r) (ZMod p) p
      ∀ [Fintype (Subtype (Products.firstRows M₁ M₂ L N t (D + 382)))]
        [Fintype (Subtype (Products.secondRows M₁ M₂ L N t c))],
      ∃ V : ((Fin (m₁/r+1) × Fin (m₂/r+1)) × Products.Jet J) →
          Probe M₁ M₂ L N t c (D + 382) → Pool ι (ZMod p),
        ∀ i, Decodes k J M₁ M₂ (exponent N k t J (D + 382)) (c * t * p) G i (V i) := by
  obtain ⟨p₀,hp₀⟩ := of_window_pairs_field hw hm hc hL hL₀
  exact ⟨p₀, fun p _ hp => hp₀ p hp (ZMod p)⟩

end Singmaster.Decoder
