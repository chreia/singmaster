module

public import Pascal.Decoder.Wiring
public import Pascal.Decoder.Projection
public import Pascal.Decoder.Raw
public import Pascal.Products.Channel

/-!
# Decoding on the exact dyadic plan

At this choice of the packet sizes, both degree inequalities of the decoder
hold with equality. Neither the center labels nor the helper set enter
the choice of channel cutoff.
-/

@[expose] public section

namespace Singmaster.Decoder

open Products (Plan Probe)
open Rectangle (Tag)

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {p t n m n' m' U D : ℕ} {h : Left t n m} {h' : Left t n' m'}

/-- The ordinary columns and packet spaces in the common operator. -/
abbrev Planned (σ : Plan) (ι K : Type) [Field K] (p t m m' : ℕ) :=
  WindowOperator ι K p (σ.packet t*p) (σ.channelCost*σ.packet t*p)
    (σ.labels m) (σ.labels m') (σ.side m) (σ.side m') σ.e σ.blocks
    (σ.power t) (σ.jet t) σ.C σ.D

abbrev PlannedBundle (σ : Plan) [Fact p.Prime] [CharP K p]
    (h : Left t n m) (h' : Left t n' m') (Φ : Planned σ ι K p t m m') :=
  Bundle h h' (Nat.div_le_self m σ.r) (Nat.div_le_self m' σ.r) σ.e σ.blocks
    σ.errors (σ.power t) (σ.jet t) σ.C σ.D Φ

theorem plan_bundle {σ : Plan} (ready : σ.Ready t) (hw : WindowPairs D U h h')
    (hm : m ≤ m') (hD : σ.D = D + 382)
    (hC : 4 * U + 2 * σ.D + 8 ≤ σ.C) (he : 20 * U ≤ σ.e) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ (K : Type) [Field K] [CharP K p] (ι : Type) [DecidableEq ι] [Fintype ι],
    Fintype.card ι = σ.blocks →
    ∃ Φ : Planned σ ι K p t m m', PlannedBundle σ h h' Φ := by
  rw [hD] at hC
  obtain ⟨p₀,hp₀⟩ := exists_bundle hw hm hC he σ.weight
  refine ⟨p₀, ?_⟩
  intro p _ hp K _ _ ι _ _ hι
  have hcap := ready.packet_size p
  have hb := ready.budget
  unfold PlannedBundle Planned
  rw [hD] at hb ⊢
  exact hp₀ p hp K ι σ.r σ.blocks _ _ _ _ _ hι hb hcap.2.le hcap.1.le

end Singmaster.Decoder
