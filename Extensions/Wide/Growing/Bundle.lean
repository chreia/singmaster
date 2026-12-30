module

public import Wide.Growing.Columns.Rectangle
public import Wide.Growing.Decoder

/-!
# A common operator from a family of sampled polynomial rows

The target and each helper may use their own ordinary grid. Their
channel shifts and polynomial rows are specified separately. The same
linear operator then works for every choice of transport matrices.
-/

@[expose] public section

namespace Singmaster.Decoder

open Products (Plan Grid)
open Products.Plan (Sample BankReady)
open Rectangle (Tag castPoint interpolation)

variable {σ : Plan} {t m n p d L : ℕ} [Fact p.Prime]
variable [Fintype (Subtype (Products.firstRows (σ.side m) (σ.side n) σ.e σ.blocks (σ.power t) σ.D))]
variable [Fintype (Subtype (Products.secondRows (σ.side m) (σ.side n) σ.e σ.blocks (σ.power t) σ.C))]

theorem coded_of_rows (s : σ.Family t m n)
    (V : Tag (σ.labels m) (σ.labels n) (σ.jet t) →
      ProbeRow σ t m n → Packet.Channels (Channel (Fin σ.blocks)) (ZMod p))
    (ht : ∃ g : Grid (Fin (σ.labels m)) (Fin (σ.labels n)) (ZMod p),
      castPoint (ZMod p) s.target.point = g.point ∧ TargetWide p d L g s.mainShift V)
    (hh : ∀ ℓ : Sample t, ∃ g : Grid (Fin (σ.labels m)) (Fin (σ.labels n)) (ZMod p),
      castPoint (ZMod p) (s.auxiliary ℓ).point = g.point ∧
      HelperWide p d L (σ.side m) (Majority.exponent σ.blocks σ.errors (σ.power t) (σ.jet t) σ.D)
        g (s.auxShift ℓ) V)
    (hd : σ.packet t*p + d ≤ σ.channelCost*σ.packet t*p)
    (hL : σ.channels*(σ.packet t*p) + σ.errors*d ≤ L) :
    ∃ Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m n, Coded s Φ := by
  have hA : Fintype.card (Channel (Fin σ.blocks)) * (σ.packet t*p) + σ.errors*d ≤ L := by
    rw [← BankReady.channel_count] at hL
    exact hL
  refine ⟨operatorWide (σ.packet t*p) (σ.channelCost*σ.packet t*p) V, ?_⟩
  constructor
  · intro I O R S input output source base Z c
    obtain ⟨g,hg,h⟩ := ht
    exact rectangle_targetWide h hd hA (interpolation _ _ _) input output source base
      s.target.point Z c hg
  · intro ℓ I O R S input output source base Z c
    obtain ⟨g,hg,h⟩ := hh ℓ
    exact rectangle_helperWide h hd hA (interpolation _ _ _) input output source base
      (s.auxiliary ℓ).point Z c hg

end Singmaster.Decoder
