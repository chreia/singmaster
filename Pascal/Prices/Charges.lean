module

public import Pascal.Prices.Rank

/-!
# Transport costs at a prepared pair of rows
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Products

variable {σ : Plan} {t j g : ℕ} {τ W K : ℝ}

abbrev Scheduled (σ : Plan) (j g t : ℕ) :=
  Dyadic σ.channelCost j g σ.v σ.R σ.packetIndex (heightIndex t)

namespace Tuned

variable (z : Tuned σ j g τ W K)

include z

omit z in
theorem price_bounds (ready : σ.Ready t) (s : Scheduled σ j g t) :
    s.commonBits+(s.targetBits+s.helperBits) ≤
      transportCost σ.channelCost j g * σ.packet t * depth t σ.v ∧
    s.commonBits+s.helperBits ≤
      transportCost σ.channelCost j g * σ.packet t * depth t (σ.v+σ.R) := by
  rw [ready.packet_div]
  exact ⟨s.target_total, s.helper_total⟩

theorem charges {TA TH : ℕ} (ready : σ.Ready t) (s : Scheduled σ j g t)
    (hTA : TA ≤ 2^(σ.channels * (s.commonBits+(s.targetBits+s.helperBits))))
    (hTH : TH ≤ 2^(σ.channels * (s.commonBits+s.helperBits))) :
    Charged t (dataHeight t) TA ∧ Charged t (dataHeight t) (TH^σ.m) :=
  ready.transport_charges z.cost z.words (price_bounds ready s).1
    (price_bounds ready s).2 hTA hTH

theorem channels_charged {ι : Type*} [Fintype ι] (hi : Fintype.card ι = σ.blocks)
    (ready : σ.Ready t) (s : Scheduled σ j g t) :
    Charged t (dataHeight t)
      (2^((s.commonBits+(s.targetBits+s.helperBits))*Fintype.card (ι × Fin 4))) ∧
    Charged t (dataHeight t)
      ((2^((s.commonBits+s.helperBits)*Fintype.card (ι × Fin 4)))^σ.m) := by
  apply z.charges ready s
  all_goals
    rw [Fintype.card_prod, hi, Fintype.card_fin]
    unfold Plan.channels
    exact le_of_eq (by congr 1; ac_rfl)

end Tuned
end Singmaster.Prices
