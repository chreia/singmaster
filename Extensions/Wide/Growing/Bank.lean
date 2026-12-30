module

public import Pascal.Prices.Bank
public import Wide.Growing.Scheduled

/-!
# Cut bounds for independent channel shifts

The original rank prices and mask sizes apply to the target and to every
helper stack allowed by the same cardinality bound.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real Products Packet Fintype
open Products.Plan (BankReady Sample)

variable {σ : Plan} {j g t m m' p : ℕ} {τ W K : ℝ}

theorem diagonalSize_boundWide (s : σ.Family t m m') :
    log (diagonalSize σ t m m') ≤ log σ.ratio + log (tagSize σ t m m') :=
  Rectangle.diagBox_log s.shape

section

variable (b : σ.BankReady t j g) (s : σ.Family t m m')

def mainErrorWide (p : ℕ) [Fact p.Prime] :=
  Cuts.rectangle (Rectangle.actual (ZMod p) s.target.point
    (Rectangle.interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (Rectangle.primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D) (σ.jet t))
    ((b.mainBankWide s p).error σ.errors)

def stackErrorWide (p : ℕ) [Fact p.Prime] {H : Type*} (ν : H → Sample t) :=
  Cuts.rectangle (Rectangle.actual (ZMod p)
    (Rectangle.stacked (fun i => s.auxiliary (ν i)))
    (Rectangle.interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (Rectangle.difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors (σ.power t)
      (σ.jet t) σ.C σ.D) (σ.jet t))
    ((b.stackBankWide s p ν).error σ.errors)

end

namespace Tuned

variable (z : Tuned σ j g τ W K) (s : σ.Family t m m') (b : σ.BankReady t j g)
    [Fact p.Prime]

include z

theorem main_cutWide (hp : bits t^3 ≤ p) :
    CutOracle b p m m' (mainErrorWide b s p) := by
  let : Nonempty b.grid.pass.Index := Fintype.card_pos_iff.mp b.grid.index_pos
  have hcut := Rectangle.cut_size s.shape
  have ht : card (BankReady.Label σ m m') * card (Jet (σ.jet t)) ≤
      σ.m^2 * tagSize σ t m m' := by
    rw [← tagSize_eq]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos z.m_pos)
  exact z.prices b.grid.order_pos (tagSize_pos σ t m m') (BankReady.channel_count σ)
    (Rectangle.target_slices (ZMod p) s.shape s.target.point)
    (b.main_repairWide s hp) hcut hcut ht b.main_mask_card.le b.outer_mask_card.le

theorem stack_cutWide {H : Type*} [Fintype H] (hp : bits t^3 ≤ p) (ν : H → Sample t)
    (hH : card H ≤ σ.m^2) :
    CutOracle b p m m' (stackErrorWide b s p ν) := by
  let : Nonempty b.grid.pass.Index := Fintype.card_pos_iff.mp b.grid.index_pos
  have hcut := Rectangle.cut_size s.shape
  have ht : card (H × BankReady.Label σ m m') * card (Jet (σ.jet t)) ≤
      σ.m^2 * tagSize σ t m m' := by
    rw [card_prod, Nat.mul_assoc, ← tagSize_eq]
    exact Nat.mul_le_mul_right _ hH
  exact z.prices b.grid.order_pos (tagSize_pos σ t m m') (BankReady.channel_count σ)
    (Rectangle.helper_slices (ZMod p) s.shape (Rectangle.stacked (fun i => s.auxiliary (ν i))))
    (b.stack_repairWide s hp ν) hcut hcut ht b.main_mask_card.le b.outer_mask_card.le

end Tuned
end Singmaster.Prices
