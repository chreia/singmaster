module

public import Wide.Growing.Data
public import Pascal.Final.Wires
public import Wide.Growing.Scheduled

/-!
# Wire alphabets at the two masks

Each mask is the first coordinate of a product decomposition of the same
wire. The inverse of the integral target transport is rational.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Growing

open Products (Plan)
open Products.Plan.BankReady (Channels Label)
open Rectangle (readIn readOut)

open Singmaster.Final (splitWire)

namespace Data

variable {t m m' : ℕ} {σ : Plan} {j g : ℕ} {τ W K : ℝ}
    {centers : σ.Family t m m'} (d : Data σ j g τ W K centers)

abbrev NegMask := Channels σ → d.bank.InputMask
abbrev PosMask := Channels σ → d.bank.OutputMask
abbrev NegCopies := Channels σ → d.bank.grid.pass.Multiplicity d.bank.grid.common.route.first
abbrev PosCopies := Channels σ → d.bank.grid.pass.Multiplicity d.bank.grid.pass.outer.first

def inEquiv : d.bank.Wire ≃ d.NegMask × d.NegCopies :=
  splitWire (Channels σ) (d.bank.grid.pass.readerOrder d.bank.grid.common_dvd)

def outEquiv : d.bank.Wire ≃ d.PosMask × d.PosCopies :=
  splitWire (Channels σ) (d.bank.grid.pass.readerOrder d.bank.grid.outer_dvd)

theorem inEquiv_fst (x : d.bank.Wire) : (d.inEquiv x).1 = readIn d.bank x := rfl

theorem outEquiv_fst (x : d.bank.Wire) : (d.outEquiv x).1 = readOut d.bank x := rfl

theorem neg_card : Fintype.card d.NegMask = Prices.maskCard j ^ σ.channels := by
  rw [Fintype.card_fun, Plan.BankReady.channel_count, d.bank.main_mask_card]

theorem pos_card : Fintype.card d.PosMask = Prices.maskCard (j+g) ^ σ.channels := by
  rw [Fintype.card_fun, Plan.BankReady.channel_count, d.bank.outer_mask_card]

theorem wire_nonempty : Nonempty d.bank.Wire := Fintype.card_pos_iff.mp d.bank.wire_pos

theorem mainInverse (l : Label σ m m') :
    ∃ D : d.bank.Wire → d.bank.Wire → ℚ, ∀ x' x,
      (∑ y, D x' y * d.bank.mainNumWide centers l y x) = if x' = x then 1 else 0 :=
  ⟨d.bank.mainInvWide centers ℚ l, d.bank.main_leftWide centers d.bank.denominator_rat l⟩

end Data
end Singmaster.Growing
