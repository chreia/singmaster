module

public import Pascal.Final.Data
public import Pascal.Prices.Bank
public import Pascal.Prices.Slope

/-!
# Logarithms of the full packet and wire alphabets

The full wire is the product over all block-coordinate pairs. Its
logarithmic size therefore has exactly the channel factor appearing in
the rank and packet estimates.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Final.Data

open Real Fintype Prices Products

variable {σ : Plan} {t n m n' m' j g p : ℕ} {τ W K : ℝ}
  {h : Left t n m} {h' : Left t n' m'} (d : Data σ j g τ W K h h')

/-- Full ambient alphabet at the input of the decoder. -/
abbrev Input (_d : Data σ j g τ W K h h') (p : ℕ) :=
  Decoder.Input (Fin σ.blocks) p (σ.channelCost*orderAt σ t*p)

/-- Full small packet alphabet at the output of the decoder. -/
abbrev Output (_d : Data σ j g τ W K h h') (p : ℕ) :=
  Decoder.Output (Fin σ.blocks) p (orderAt σ t*p)

include d

theorem wire_log :
    log (card d.bank.Wire) = σ.channels * log (indexSize d.bank) := by
  rw [d.bank.wire_card, Nat.cast_pow, Real.log_pow]

variable [Fact p.Prime]

theorem input_log :
    log (card (d.Input p)) = σ.channels * log (outputSize σ t p) := by
  change log (card (Plan.BankReady.Channels σ →
    Packet.Ambient p (σ.channelCost*orderAt σ t*p))) = _
  rw [card_fun, Plan.BankReady.channel_count,
    Nat.cast_pow, Real.log_pow]

theorem output_log :
    log (card (d.Output p)) = σ.channels * log (inputSize σ t p) := by
  change log (card (Plan.BankReady.Channels σ → Packet.Small p (orderAt σ t*p))) = _
  rw [card_fun, Plan.BankReady.channel_count,
    Nat.cast_pow, Real.log_pow]

theorem packet_fraction :
    log (inputSize σ t p) ≤ log (outputSize σ t p) ∧
    (2+horizontal g)*σ.channels*(log (outputSize σ t p)-log (inputSize σ t p)) ≤
      τ^2*((σ.channels:ℝ)*budget j) :=
  d.tuned.packet_cost p d.bank.grid.order_pos

theorem packet_difference :
    log (card (d.Output p)) ≤ log (card (d.Input p)) ∧
    (2+horizontal g)*(log (card (d.Input p)) - log (card (d.Output p))) ≤
      τ^2*((σ.channels:ℝ)*budget j) := by
  rw [d.input_log, d.output_log, ← mul_sub, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (d.packet_fraction (p := p)).1 (by positivity),
    (d.packet_fraction (p := p)).2⟩

end Singmaster.Final.Data

