module

public import Pascal.Prices.Ready
public import Pascal.Rectangle.Main
public import Pascal.Transport.ScheduledStack

/-!
# Cut inequalities for the actual target and an arbitrary helper stack
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real Products Packet Fintype
open Products.Plan (BankReady Sample)

def tagSize (σ : Plan) (t m m' : ℕ) :=
  Nat.card (Rectangle.Tag (σ.labels m) (σ.labels m') (σ.jet t))

def retainedSize (σ : Plan) (t m m' : ℕ) :=
  Nat.card (Rectangle.Tag (σ.labels m) (σ.labels m') (σ.jet t/4))

def diagonalSize (σ : Plan) (t m m' : ℕ) :=
  (Rectangle.diagBox (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D).card

abbrev orderAt (σ : Plan) (t : ℕ) := channelOrder (heightIndex t) σ.packetIndex
abbrev inputSize (σ : Plan) (t p : ℕ) [Fact p.Prime] :=
  card (Small p (orderAt σ t*p))
abbrev outputSize (σ : Plan) (t p : ℕ) [Fact p.Prime] :=
  card (Ambient p (σ.channelCost*orderAt σ t*p))

variable {σ : Plan} {j g t n m n' m' p : ℕ} {τ W K : ℝ}
  {h : Left t n m} {h' : Left t n' m'}

theorem tagSize_pos (σ : Plan) (t m m' : ℕ) : 0 < tagSize σ t m m' :=
  Rectangle.tag_positive (Nat.succ_pos _) (Nat.succ_pos _) _

theorem retainedSize_bound (σ : Plan) (t m m' : ℕ) :
    log (tagSize σ t m m') - momentLoss ≤ log (retainedSize σ t m m') := by
  have h : log (tagSize σ t m m') ≤ log (retainedSize σ t m m') + 4*log 4 :=
    Rectangle.tag_log_retained (Nat.succ_pos _) (Nat.succ_pos _) _
  unfold momentLoss
  linarith only [h, log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 16)]

theorem diagonalSize_bound (s : σ.Prepared h h') :
    log (diagonalSize σ t m m') ≤ log σ.ratio + log (tagSize σ t m m') :=
  Rectangle.diagBox_log s.shape

variable (b : σ.BankReady t j g)

abbrev indexSize := card b.grid.pass.Index

def RankPrices (p m m' : ℕ) [Fact p.Prime] (r₁ r₂ r₃ : ℕ) : Prop :=
  0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ ∧
  log r₁ ≤ σ.channels * (log (indexSize b) + log (inputSize σ t p)) +
    (log (tagSize σ t m m') + log σ.ratio) - saving (fraction σ.Q)*(σ.channels*(budget j:ℝ)) ∧
  log r₂ ≤ σ.channels * log (outputSize σ t p) + (log (tagSize σ t m m') + log σ.ratio) ∧
  log r₃ ≤ (log (tagSize σ t m m') + log σ.ratio) + (factor g+202)*(σ.channels*(budget j:ℝ))

def CutOracle (p m m' : ℕ) [Fact p.Prime] {X L I P Λ J Y R V S : Type*}
    (Z : Cuts.Left X L I P → Cuts.Middle Λ J Y → Cuts.Right R V S → ZMod p) : Prop :=
  Z ≠ 0 → ∃ r₁ r₂ r₃ : ℕ, Cuts.ThreeCuts Z r₁ r₂ r₃ ∧ RankPrices b p m m' r₁ r₂ r₃

def mainError (p : ℕ) [Fact p.Prime] (h : Left t n m) (h' : Left t n' m') :=
  Cuts.rectangle (Rectangle.actual (ZMod p) (σ.target h h').point
    (Rectangle.interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (Rectangle.primary (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D) (σ.jet t))
    ((b.mainBank p h h').error σ.errors)

def stackError (s : σ.Prepared h h') (p : ℕ) [Fact p.Prime] {H : Type*} (ν : H → Sample t) :=
  Cuts.rectangle (Rectangle.actual (ZMod p)
    (Rectangle.stacked (fun i => s.auxiliary (ν i)))
    (Rectangle.interpolation (σ.labels m) (σ.labels m') (σ.jet t))
    (Rectangle.difference (σ.side m) (σ.side m') σ.e σ.blocks σ.errors (σ.power t)
      (σ.jet t) σ.C σ.D) (σ.jet t))
    ((b.stackBank s p ν).error σ.errors)

theorem tagSize_eq (σ : Plan) (t m m' : ℕ) :
    tagSize σ t m m' = card (BankReady.Label σ m m') * card (Jet (σ.jet t)) := by
  rw [tagSize, Nat.card_eq_fintype_card, card_prod]

namespace Tuned

variable {b} (z : Tuned σ j g τ W K) (s : σ.Prepared h h') (b : σ.BankReady t j g)
    [Fact p.Prime]

include z s

theorem main_cut (hp : bits t^3 ≤ p) :
    CutOracle b p m m' (mainError b p h h') := by
  let : Nonempty b.grid.pass.Index := Fintype.card_pos_iff.mp b.grid.index_pos
  have hcut := Rectangle.cut_size s.shape
  have ht : card (BankReady.Label σ m m') * card (Jet (σ.jet t)) ≤
      σ.m^2 * tagSize σ t m m' := by
    rw [← tagSize_eq]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos z.m_pos)
  exact z.prices b.grid.order_pos (tagSize_pos σ t m m') (BankReady.channel_count σ)
    (Rectangle.target_slices (ZMod p) s.shape (σ.target h h').point)
    (b.main_repair s hp) hcut hcut ht b.main_mask_card.le b.outer_mask_card.le

theorem stack_cut {H : Type*} [Fintype H] (hp : bits t^3 ≤ p) (ν : H → Sample t)
    (hH : card H ≤ σ.m^2) :
    CutOracle b p m m' (stackError b s p ν) := by
  let : Nonempty b.grid.pass.Index := Fintype.card_pos_iff.mp b.grid.index_pos
  have hcut := Rectangle.cut_size s.shape
  have ht : card (H × BankReady.Label σ m m') * card (Jet (σ.jet t)) ≤
      σ.m^2 * tagSize σ t m m' := by
    rw [card_prod, Nat.mul_assoc, ← tagSize_eq]
    exact Nat.mul_le_mul_right _ hH
  exact z.prices b.grid.order_pos (tagSize_pos σ t m m') (BankReady.channel_count σ)
    (Rectangle.helper_slices (ZMod p) s.shape (Rectangle.stacked (fun i => s.auxiliary (ν i))))
    (b.stack_repair s hp ν) hcut hcut ht b.main_mask_card.le b.outer_mask_card.le

end Tuned
end Singmaster.Prices
