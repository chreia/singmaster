module

public import Pascal.Products.ScheduledWord
public import Pascal.Prices.Expense

/-!
# Strict logarithmic tests for the ordinary word

The target and helper letter bounds include integer transport
numerators and all Taylor multiplicities. The volume term counts
each site alphabet of a single letter. The word comparison accounts
for the helper choices and the marked position.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Products.Plan

open Real Prices

variable {σ : Plan} {t n n' m m' K A B TA TH V L : ℕ}
    {h : Left t n m} {h' : Left t n' m'} [Fintype (σ.Probes t m m')]

namespace Prepared

variable (s : σ.Prepared h h')

def Tests (V TA TH : ℕ) (z : ℝ) : Prop :=
  2*expense V z σ.m (log (σ.highLetter h h' TA)) (log (s.helperLetter TH)) <
      ∑ p ∈ samplePrimes t, log p ∧
  xi σ.D ∈ Set.Ioo (0:ℝ) 1 ∧
  expense V z σ.m (log (σ.lowLetter h h' TA)) (log (s.helperLetter TH)) <
    (1-xi σ.D)*log (σ.guaranteedPower t)

theorem tests {z : ℝ} (hm : 0 < σ.m) (ha : 0 < TA) (hb : 0 < TH)
    (hTA : Charged t (dataHeight t) TA) (hTH : Charged t (dataHeight t) (TH^σ.m))
    (hf : expenseThreshold V L σ.m σ.D σ.C ≤ bits t)
    (hz : z ≤ (V:ℝ)*(L+1)*dataHeight t) : s.Tests V TA TH z := by
  have hl := σ.lowLetter_pos h h' ha
  have hh := σ.highLetter_pos h h' ha
  have hd := s.helperLetter_pos hb
  exact expense_tests (s.word_bounds hTA hTH) s.ready.value_gt_one hm σ.divisor
    (Nat.mul_pos hl (Nat.pow_pos hd)) (Nat.mul_pos hh (Nat.pow_pos hd)) hf hz
    (expense_factor hl hd σ.m).le (expense_factor hh hd σ.m).le

theorem tests_of_costs {z : ℝ} (hm : 0 < σ.m) (ha : 0 < TA) (hb : 0 < TH)
    (hK : 400*K ≤ 4^σ.v) (hR : σ.m ≤ 4^σ.R)
    (hA : A ≤ K * σ.packet t * depth t σ.v)
    (hB : B ≤ K * σ.packet t * depth t (σ.v+σ.R))
    (hTA : TA ≤ 2^(σ.channels*A)) (hTH : TH ≤ 2^(σ.channels*B))
    (hf : expenseThreshold V L σ.m σ.D σ.C ≤ bits t)
    (hz : z ≤ (V:ℝ)*(L+1)*dataHeight t) : s.Tests V TA TH z := by
  obtain ⟨hta,hth⟩ := s.ready.transport_charges hK hR hA hB hTA hTH
  exact s.tests hm ha hb hta hth hf hz

variable {ι : Type*} [Fintype ι] (X : ι → Type*) [∀ i, Fintype (X i)]

theorem tests_of_alphabets (hm : 0 < σ.m) (ha : 0 < TA) (hb : 0 < TH)
    (hTA : Charged t (dataHeight t) TA) (hTH : Charged t (dataHeight t) (TH^σ.m))
    (hf : expenseThreshold (Fintype.card ι) L σ.m σ.D σ.C ≤ bits t)
    (hx : ∀ i, Fintype.card (X i) ≤ 2^((L+1)*dataHeight t)) :
    s.Tests (Fintype.card ι) TA TH (∑ i, log (Fintype.card (X i))) :=
  s.tests hm ha hb hTA hTH hf (volume_le X hx)

theorem tests_of_bits (hm : 0 < σ.m) (hK : 400*K ≤ 4^σ.v) (hR : σ.m ≤ 4^σ.R)
    (hA : A ≤ K * σ.packet t * depth t σ.v)
    (hB : B ≤ K * σ.packet t * depth t (σ.v+σ.R))
    (hf : expenseThreshold (Fintype.card ι) L σ.m σ.D σ.C ≤ bits t)
    (hx : ∀ i, Fintype.card (X i) ≤ 2^((L+1)*dataHeight t)) :
    s.Tests (Fintype.card ι) (2^(σ.channels*A)) (2^(σ.channels*B))
      (∑ i, log (Fintype.card (X i))) :=
  s.tests_of_costs hm (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    hK hR hA hB le_rfl le_rfl hf (volume_le X hx)

end Prepared

end Singmaster.Products.Plan
