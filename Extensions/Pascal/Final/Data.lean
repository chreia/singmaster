module

public import Pascal.Decoder.Endpoints
public import Pascal.Prices.Ready

/-!
# Data for the arithmetic comparison

A single pair of binomial representations fixes the integral target,
all sample rectangles and all transport matrices. The operator identities
are available after choosing any sufficiently large residue characteristic.
-/

@[expose] public section

namespace Singmaster.Final

open Products (Plan bits)

variable {t n m n' m' : ℕ}

/-- All parameters here are independent of the residue characteristic. -/
structure Data (σ : Plan) (j g : ℕ) (τ W K : ℝ)
    (h : Left t n m) (h' : Left t n' m') : Prop where
  tuned : Prices.Tuned σ j g τ W K
  ordered : m < m'
  prepared : σ.Prepared h h'
  bank : σ.BankReady t j g
  expense : σ.expenseFloor ≤ bits t
  available : Decoder.Available σ h h'

/-- The comparison uses only the geometry and the ordinary divisor
to specify its two fixed constants. -/
def Contradiction (D g : ℕ) (τ W K : ℝ) : Prop :=
  ∀ {σ : Plan} {j t n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'},
    σ.D = D → Data σ j g τ W K h h' → False

/-- The horizontal parameter is `Prices.horizontal g`. The width and
the additive loss may both be chosen after the geometry. -/
def Certificate : Prop :=
  ∀ (D g : ℕ) (τ : ℝ), 0 < D → 0 < τ → τ ≤ 1 →
    ∃ W K : ℝ, 1 ≤ W ∧ 0 ≤ K ∧ Contradiction D g τ W K

namespace Data

variable {σ : Plan} {j g : ℕ} {τ W K : ℝ} {h : Left t n m} {h' : Left t n' m'}
variable (d : Data σ j g τ W K h h')

include d

theorem tests [Fintype (σ.Probes t m m')] {S : Type} [Fintype S] (hs : Fintype.card S = 9) :
    d.prepared.Tests (Fintype.card S) d.bank.mainBound d.bank.auxBound
      (∑ _ : S, Real.log (Fintype.card (σ.SiteData d.bank.Wire t m m'))) :=
  d.tuned.tests d.prepared d.bank d.expense hs

end Data
end Singmaster.Final
