module

public import Pascal.Prices.Selection
public import Wide.FixedWide.Prepared

/-!
# Choosing the number of channels after fixing the digit length

The ratio of the two ordinary dimensions grows polynomially with the
number of channels. Its logarithm can still be absorbed in the rank gain.
-/

@[expose] public section
noncomputable section
namespace Singmaster.Prices

open Real Products Hermite Packet

variable {D e : ℕ}

theorem selectWide (k C : ℕ) (hD : 0 < D) (he : 0 < e) :
    ∃ (g : ℕ) (τ : ℝ), 0 < τ ∧ τ ≤ 1 ∧
      ∀ (W K : ℝ), 0 ≤ W → ∃ (σ : Plan) (j : ℕ),
        σ.D = D ∧ σ.C = C ∧ σ.e = e ∧
        σ.channelCost ≤ σ.Q ∧ FixedWide.length σ k + 3 ≤ 2*σ.n ∧ Tuned σ j g τ W K := by
  obtain ⟨a,ha⟩ := choose_dyadic (80*(C+1))
  obtain ⟨d,hd⟩ := choose_dyadic (max (40*(C+D+1)) (1+4*4^a*C))
  obtain ⟨g,τ,hc⟩ := calibrate (fraction_pos (show 0 < 4^d by positivity))
  refine ⟨g,τ,hc.ordinate,hc.small,?_⟩
  intro W K hW
  let L := 1+4*4^a*C
  obtain ⟨j,hj⟩ := choose_base hc (fixedLoss L) (log (dimConst L 1))
  obtain ⟨v,hv⟩ := choose_dyadic (400*transportCost L j g)
  let r := max (8*max 900 (max (6*D) (4^v))+2) (8*e+2)
  have hr := rowConstant_pos r he Nat.one_pos C D (show 0 < 4^a by positivity)
  let f := max 900 (max (6*D) (4^v)) / k + 1 + 3
  obtain ⟨n,hn,hsep⟩ := choose_count hr hW hc.ordinate
    (Nat.cast_pos.mpr (budget_pos j)) K momentLoss (max d f)
  let m := word (4*4^n) (budget j)
  obtain ⟨R,hR⟩ := choose_dyadic m
  have hw : m ≤ 4^(R+1) := hR.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let σ : Plan := ⟨D,C,e,n,a,d,v,R+1,m,hD,he,ha,(max_le_iff.mp hd).1,(max_le_iff.mp hn).1⟩
  have hratio : σ.ratio = rowConstant r e 1 C D (4^a)*(4^n)^4 :=
    rowConstant_scale r e (4^n) C D (4^a)
  refine ⟨σ,j,rfl,rfl,rfl,(max_le_iff.mp hd).2,
    ((max_le_iff.mp hn).2.trans (show n ≤ 2*n by omega)),hc,hj,hv,rfl,Nat.succ_pos _,hw,?_⟩
  rw [hratio]
  exact hsep

end Singmaster.Prices
