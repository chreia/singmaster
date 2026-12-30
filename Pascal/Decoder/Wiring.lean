module

public import Pascal.Decoder.Schedule
public import Pascal.Decoder.Bundle
public import Pascal.Products.PacketSize

/-!
# Scheduled rectangle decoding in all sufficiently large characteristics

The threshold depends only on the two binomial representations and their
window pairs. The field, packet dimensions, block count and transport
matrices may all be specified later.
-/

@[expose] public section

namespace Singmaster.Decoder

open Products (BlockSchedule)
open Majority (Budget)

variable {g n₁ n₂ m₁ m₂ C D U L : ℕ} {h : Left g n₁ m₁} {H : Left g n₂ m₂}

/-- Uniform rectangle decoding with freely chosen packet dimensions. -/
theorem exists_bundle (hw : WindowPairs D U h H) (hm : m₁ ≤ m₂)
    (hc : 4 * U + 2 * (D + 382) + 8 ≤ C) (hL : 20 * U ≤ L) (hL₀ : 0 < L) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ (K : Type) [Field K] [CharP K p] (ι : Type) [DecidableEq ι] [Fintype ι]
      (r B k t J A N : ℕ), Fintype.card ι = B →
    Budget B k t J C (D + 382) → A + C*t*p ≤ N → 4*A ≤ J*p →
      ∃ Φ : WindowOperator ι K p A N (m₁/r+1) (m₂/r+1) (m₁+m₁/r) (m₂+m₂/r)
          L B t J C (D + 382),
        Bundle h H (Nat.div_le_self m₁ r) (Nat.div_le_self m₂ r) L B k t J C (D + 382) Φ := by
  obtain ⟨p₀,hp₀⟩ := of_window_pairs_field hw hm hc hL hL₀
  refine ⟨p₀, ?_⟩
  intro p _ hp K _ _ ι _ _ r B k t J A N hB hb hd hA
  subst B
  have hm₁ := Nat.add_pos_left h.1.1 (m₁/r)
  have hm₂ := Nat.add_pos_left H.1.1 (m₂/r)
  let _ : Fintype (Subtype (Products.firstRows (m₁+m₁/r) (m₂+m₂/r) L (Fintype.card ι) t (D+382))) :=
    (firstRows_finite (Fintype.card ι) t (D+382) hm₁ hm₂ hL₀).fintype
  let _ : Fintype (Subtype (Products.secondRows (m₁+m₁/r) (m₂+m₂/r) L (Fintype.card ι) t C)) :=
    (secondRows_finite (Fintype.card ι) t C hm₁ hm₂ hL₀).fintype
  obtain ⟨V, hv⟩ := hp₀ p hp K r ι k t J hb
  exact ⟨operator A N V, bundle_of_decodes h H _ _ hv hd hA⟩

/-- The scheduled power, order, aperture and cutoff give a common decoder
for the target and all helper moduli coprime to the binomial value. -/
theorem scheduled_bundle (hw : WindowPairs D U h H) (hm : m₁ ≤ m₂)
    (hc : 4 * U + 2 * (D + 382) + 8 ≤ C) (hL : 20 * U ≤ L) (hL₀ : 0 < L) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ (K : Type) [Field K] [CharP K p] (ι : Type) [DecidableEq ι] [Fintype ι]
      (r H₀ B P Q c R : ℕ), Fintype.card ι = B →
    BlockSchedule H₀ B P Q C (D + 382) → C+1 ≤ c → 4*c*P ≤ R →
      let t := H₀ / B
      let J := t / P
      let k := B / Q
      let N := c*t*p
      let A := N / R
      ∃ Φ : WindowOperator ι K p A N (m₁/r+1) (m₂/r+1) (m₁+m₁/r) (m₂+m₂/r)
          L B t J C (D + 382),
        Bundle h H (Nat.div_le_self m₁ r) (Nat.div_le_self m₂ r) L B k t J C (D + 382) Φ := by
  obtain ⟨p₀,hp₀⟩ := exists_bundle hw hm hc hL hL₀
  refine ⟨p₀, ?_⟩
  intro p _ hp K _ _ ι _ _ r H₀ B P Q c R hB b hC hR
  have hcap := b.packet_cap hC hR p
  exact hp₀ p hp K ι r B _ _ _ _ _ hB b.budget hcap.2 hcap.1

end Singmaster.Decoder
