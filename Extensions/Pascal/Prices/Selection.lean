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

variable {D e : ℕ}

theorem select (C : ℕ) (hD : 0 < D) (he : 0 < e) :
    ∃ (g : ℕ) (τ : ℝ), 0 < τ ∧ τ ≤ 1 ∧
      ∀ (W K : ℝ), 0 ≤ W → ∃ (σ : Plan) (j : ℕ),
        σ.D = D ∧ σ.C = C ∧ σ.e = e ∧ Tuned σ j g τ W K := by
  obtain ⟨a,ha⟩ := choose_dyadic (80*(C+1))
  obtain ⟨d,hd⟩ := choose_dyadic (40*(C+D+1))
  obtain ⟨g,τ,hc⟩ := calibrate (fraction_pos (show 0 < 4^d by positivity))
  refine ⟨g,τ,hc.ordinate,hc.small,?_⟩
  intro W K hW
  let L := 1+4*4^a*C
  obtain ⟨j,hj⟩ := choose_base hc (fixedLoss L) (log (dimConst L 1))
  obtain ⟨v,hv⟩ := choose_dyadic (400*transportCost L j g)
  let r := max (8*max 900 (max (6*D) (4^v))+2) (8*e+2)
  have hr := rowConstant_pos r he Nat.one_pos C D (show 0 < 4^a by positivity)
  obtain ⟨n,hn,hsep⟩ := choose_count hr hW hc.ordinate
    (Nat.cast_pos.mpr (budget_pos j)) K momentLoss d
  let m := word (4*4^n) (budget j)
  obtain ⟨R,hR⟩ := choose_dyadic m
  have hw : m ≤ 4^(R+1) := hR.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let σ : Plan := ⟨D,C,e,n,a,d,v,R+1,m,hD,he,ha,hd,hn⟩
  have hratio : σ.ratio = rowConstant r e 1 C D (4^a)*(4^n)^4 :=
    rowConstant_scale r e (4^n) C D (4^a)
  refine ⟨σ,j,rfl,rfl,rfl,hc,hj,hv,rfl,Nat.succ_pos _,hw,?_⟩
  rw [hratio]
  exact hsep

end Singmaster.Prices
