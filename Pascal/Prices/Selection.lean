module

public import Pascal.Prices.Costs
public import Pascal.Prices.Count
public import Pascal.Prices.Expense
public import Pascal.Products.ChannelCharges

/-!
# Fixed parameter choices before the rows and certificate field

The ordinary order and error denominators determine the available
packet fraction. The geometry comes next. Its fixed losses enter the
choice of block count, with the word length and helper depth chosen last.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real Products Hermite Packet

def fixedLoss (L : ℕ) :=
  max (2*L) (Nat.clog 2 (passLoss (lossConst L 1)*dimConst L 1))

theorem pass_loss_le (L : ℕ) :
    passLoss (lossConst L 1)*dimConst L 1 ≤ 2^fixedLoss L :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem common_loss_le (L : ℕ) :
    pathLoss (lossConst L 1)*dimConst L 1 ≤ 2^fixedLoss L := by
  exact le_trans (Nat.mul_le_mul_right _
    (show pathLoss (lossConst L 1) ≤ passLoss (lossConst L 1) by unfold passLoss; omega))
      (pass_loss_le L)

structure Tuned (σ : Plan) (j g : ℕ) (τ W K : ℝ) : Prop where
  calibration : Calibration (fraction σ.Q) g τ
  masks : BaseScale (fraction σ.Q) τ g (fixedLoss σ.channelCost) j
    (log (dimConst σ.channelCost 1))
  cost : 400*transportCost σ.channelCost j g ≤ 4^σ.v
  length : σ.m = word σ.channels (budget j)
  gap : 1 ≤ σ.R
  words : σ.m ≤ 4^σ.R
  separated : K + W*(log σ.ratio + momentLoss + log 3) <
    2*(τ^2*((σ.channels:ℝ)*budget j))

end Singmaster.Prices
