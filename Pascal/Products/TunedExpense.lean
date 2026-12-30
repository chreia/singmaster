module

public import Pascal.Products.SiteExpense
public import Pascal.Prices.Charges

/-!
# Arithmetic comparisons for the tuned transport grid

The channel word alphabet is taken directly from the common transport
pass. The exponent assigned to the nine site alphabets only depends
on the selected plan.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan

open Prices Real

variable {σ : Plan} {t n n' m m' j g V : ℕ}
    {h : Left t n m} {h' : Left t n' m'} {τ W K : ℝ}

/-- The full site threshold, with 18 H bits per channel. -/
def expenseFloor (σ : Plan) := σ.siteThreshold 9 18

theorem channel_count {ι : Type} [Fintype ι] (hi : Fintype.card ι = σ.blocks) :
    Fintype.card (ι × Fin 4) = σ.channels := by
  rw [Fintype.card_prod, Fintype.card_fin, hi, Nat.mul_comm]
  rfl

namespace Prepared

variable (s : σ.Prepared h h') [Fintype (σ.Probes t m m')]
    (z : Tuned σ j g τ W K) (q : Scheduled σ j g t)

include z

theorem tuned_tests {S ι : Type} [Fintype S] [Fintype ι] [DecidableEq ι]
    (hs : Fintype.card S = V) (hi : Fintype.card ι = σ.blocks)
    (hf : σ.siteThreshold V 18 ≤ bits t) :
    s.Tests (Fintype.card S)
      (2^((q.commonBits+(q.targetBits+q.helperBits))*Fintype.card (ι × Fin 4)))
      (2^((q.commonBits+q.helperBits)*Fintype.card (ι × Fin 4)))
      (∑ _ : S, log (Fintype.card (σ.SiteData (ι × Fin 4 → q.pass.Index) t m m'))) := by
  obtain ⟨hta,hth⟩ := z.channels_charged hi s.ready q
  exact s.site_tests hs (channel_count hi) q.index_le z.m_pos
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) hta hth hf

theorem nine_tests {S ι : Type} [Fintype S] [Fintype ι] [DecidableEq ι]
    (hs : Fintype.card S = 9) (hi : Fintype.card ι = σ.blocks) (hf : σ.expenseFloor ≤ bits t) :
    s.Tests (Fintype.card S)
      (2^((q.commonBits+(q.targetBits+q.helperBits))*Fintype.card (ι × Fin 4)))
      (2^((q.commonBits+q.helperBits)*Fintype.card (ι × Fin 4)))
      (∑ _ : S, log (Fintype.card (σ.SiteData (ι × Fin 4 → q.pass.Index) t m m'))) :=
  s.tuned_tests z q hs hi hf

end Prepared

end Singmaster.Products.Plan
