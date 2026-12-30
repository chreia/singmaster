module

public import Pascal.Products.ScheduledHelpers

/-!
# Arithmetic input for the scheduled word

The two positive target bounds and one helper bound include the
ordinary Taylor sums and the full integer transport costs. Only
the alphabet sizes remain for the logarithmic comparison.
-/

@[expose] public section

namespace Singmaster.Products.Plan

variable {t n n' m m' K A B TA TH : ℕ} (σ : Plan)

def guaranteedPower (t : ℕ) : ℕ :=
  guaranteed t σ.blocks σ.errors (σ.power t) (σ.jet t) σ.D

noncomputable def lowLetter (h : Left t n m) (h' : Left t n' m')
    [Fintype (σ.Probes t m m')] (TA : ℕ) :=
  letter (σ.jet t) TA ((σ.target h h').primaryMax (σ.side m) (σ.side m')
    σ.e σ.blocks (σ.power t) (σ.jet t) σ.C σ.D)

noncomputable def highLetter (h : Left t n m) (h' : Left t n' m')
    [Fintype (σ.Probes t m m')] (TA : ℕ) :=
  letter (σ.jet t) TA ((σ.target h h').ordinaryMax (σ.side m) (σ.side m')
    σ.e σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D)

theorem lowLetter_le_highLetter (h : Left t n m) (h' : Left t n' m')
    [Fintype (σ.Probes t m m')] (TA : ℕ) : σ.lowLetter h h' TA ≤ σ.highLetter h h' TA :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((σ.target h h').primaryMax_le _ _ _ _ _ _ _ _ _))

theorem lowLetter_pos (h : Left t n m) (h' : Left t n' m')
    [Fintype (σ.Probes t m m')] (hTA : 0 < TA) : 0 < σ.lowLetter h h' TA := by
  have hx : Nonempty (Fin (σ.labels m)) := ⟨⟨0,Nat.succ_pos _⟩⟩
  have hy : Nonempty (Fin (σ.labels m')) := ⟨⟨0,Nat.succ_pos _⟩⟩
  exact letter_pos hTA ((σ.target h h').primaryMax_pos _ _ _ _ _ _ _ _)

theorem highLetter_pos (h : Left t n m) (h' : Left t n' m')
    [Fintype (σ.Probes t m m')] (hTA : 0 < TA) : 0 < σ.highLetter h h' TA :=
  (σ.lowLetter_pos h h' hTA).trans_le (σ.lowLetter_le_highLetter h h' _)

namespace Prepared

variable {σ} {h : Left t n m} {h' : Left t n' m'}
  (s : σ.Prepared h h') [Fintype (σ.Probes t m m')]

noncomputable def helperLetter (TH : ℕ) := letter (σ.jet t) TH s.helperEnvelope

theorem helperLetter_pos (hTH : 0 < TH) : 0 < s.helperLetter TH :=
  letter_pos hTH s.helperEnvelope_pos

theorem helperLetter_le (p : Sample t) (TH : ℕ) :
    letter (σ.jet t) TH (s.helperMax p) ≤ s.helperLetter TH :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (s.helperMax_le p))

theorem word_bounds (hTA : Charged t (dataHeight t) TA)
    (hTH : Charged t (dataHeight t) (TH^σ.m)) :
    WordBounds t (dataHeight t) σ.D σ.C (σ.guaranteedPower t)
      (σ.lowLetter h h' TA * (s.helperLetter TH)^σ.m)
      (σ.highLetter h h' TA * (s.helperLetter TH)^σ.m) :=
  s.center.letter_bounds_at_height (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.zero_lt_of_lt s.ready.value_gt_one) s.ready.bits_gt_one s.ready.budget
    σ.target_large s.ready.total s.ready.exponential s.ready.word hTA hTH s.envelope_charged

theorem word_bounds_of_costs (hK : 400*K ≤ 4^σ.v) (hm : σ.m ≤ 4^σ.R)
    (hA : A ≤ K * σ.packet t * depth t σ.v)
    (hB : B ≤ K * σ.packet t * depth t (σ.v+σ.R))
    (hTA : TA ≤ 2^(σ.channels*A)) (hTH : TH ≤ 2^(σ.channels*B)) :
    WordBounds t (dataHeight t) σ.D σ.C (σ.guaranteedPower t)
      (σ.lowLetter h h' TA * (s.helperLetter TH)^σ.m)
      (σ.highLetter h h' TA * (s.helperLetter TH)^σ.m) := by
  obtain ⟨hta,hth⟩ := s.ready.transport_charges hK hm hA hB hTA hTH
  exact s.word_bounds hta hth

theorem word_bounds_of_bits (hK : 400*K ≤ 4^σ.v) (hm : σ.m ≤ 4^σ.R)
    (hA : A ≤ K * σ.packet t * depth t σ.v)
    (hB : B ≤ K * σ.packet t * depth t (σ.v+σ.R)) :
    WordBounds t (dataHeight t) σ.D σ.C (σ.guaranteedPower t)
      (σ.lowLetter h h' (2^(σ.channels*A)) * (s.helperLetter (2^(σ.channels*B)))^σ.m)
      (σ.highLetter h h' (2^(σ.channels*A)) * (s.helperLetter (2^(σ.channels*B)))^σ.m) :=
  s.word_bounds_of_costs hK hm hA hB le_rfl le_rfl

end Prepared

end Singmaster.Products.Plan
