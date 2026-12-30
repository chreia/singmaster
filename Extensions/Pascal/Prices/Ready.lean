module

public import Pascal.Prices.Cuts
public import Pascal.Products.TunedExpense
public import Pascal.Transport.ScheduledWires

/-!
# One threshold for the two rows, transports and arithmetic comparisons
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real Products

def rowThreshold (σ : Plan) (j g : ℕ) :=
  σ.threshold (max (σ.bankThreshold j g) σ.expenseFloor)

namespace Tuned

variable {σ : Plan} {j g t n m n' m' : ℕ} {τ W K : ℝ}
    (z : Tuned σ j g τ W K)

include z

theorem bank {h : Left t n m} {h' : Left t n' m'} (s : σ.Prepared h h')
    (hb : σ.bankThreshold j g ≤ bits t) : σ.BankReady t j g :=
  s.ready.bank z.degree z.gap hb

theorem prepare (h : Left t n m) (h' : Left t n' m') (hmm : m ≤ m')
    (hm : rowThreshold σ j g ≤ m)
    (hf : m^(rowThreshold σ j g) ≤ n) (hf' : m'^(rowThreshold σ j g) ≤ n') :
    σ.Prepared h h' ∧ σ.BankReady t j g ∧ σ.expenseFloor ≤ bits t := by
  obtain ⟨hb,s⟩ := σ.prepare h h' hmm hm hf hf'
  obtain ⟨hb,hf⟩ := max_le_iff.mp hb
  exact ⟨s,z.bank s hb,hf⟩

theorem tests {h : Left t n m} {h' : Left t n' m'} [Fintype (σ.Probes t m m')]
    (s : σ.Prepared h h') (b : σ.BankReady t j g) (hf : σ.expenseFloor ≤ bits t)
    {S : Type} [Fintype S] (hs : Fintype.card S = 9) :
    s.Tests (Fintype.card S) b.mainBound b.auxBound
      (∑ _ : S, log (Fintype.card (σ.SiteData b.Wire t m m'))) := by
  obtain ⟨ha,hb⟩ := z.charges s.ready b.grid
    (le_refl b.mainBound) (le_refl b.auxBound)
  exact s.site_tests hs (Plan.BankReady.channel_count σ) b.grid.index_le z.m_pos
    b.mainBound_pos b.auxBound_pos ha hb hf

end Tuned
end Singmaster.Prices
