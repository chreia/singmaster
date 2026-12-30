module

public import Wide.Growing.Family
public import Pascal.Prices.Ready

/-!
# A common height bound for coded families

All helper letters have one envelope. The target contributes its full
height once, whatever the length of the product being tested.
-/

@[expose] public section
noncomputable section
namespace Singmaster.Products.Plan.Family

open Real Prices

variable {σ : Plan} {t m n j g TA TH : ℕ}
    (s : σ.Family t m n) [Fintype (σ.Probes t m n)]

def lowLetter (TA : ℕ) :=
  letter (σ.jet t) TA (s.target.primaryMax (σ.side m) (σ.side n)
    σ.e σ.blocks (σ.power t) (σ.jet t) σ.C σ.D)

def highLetter (TA : ℕ) :=
  letter (σ.jet t) TA (s.target.ordinaryMax (σ.side m) (σ.side n)
    σ.e σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D)

theorem lowLetter_le_highLetter (TA : ℕ) : s.lowLetter TA ≤ s.highLetter TA :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (s.target.primaryMax_le _ _ _ _ _ _ _ _ _))

theorem lowLetter_pos (hTA : 0 < TA) : 0 < s.lowLetter TA := by
  have hx : Nonempty (Fin (σ.labels m)) := ⟨⟨0,Nat.succ_pos _⟩⟩
  have hy : Nonempty (Fin (σ.labels n)) := ⟨⟨0,Nat.succ_pos _⟩⟩
  exact letter_pos hTA (s.target.primaryMax_pos _ _ _ _ _ _ _ _)

theorem highLetter_pos (hTA : 0 < TA) : 0 < s.highLetter TA :=
  (s.lowLetter_pos hTA).trans_le (s.lowLetter_le_highLetter TA)

def helperMax (p : Sample t) :=
  (s.auxiliary p).ordinaryMax (σ.side m) (σ.side n) σ.e σ.blocks σ.errors
    (σ.power t) (σ.jet t) σ.C σ.D

def helperEnvelope := uniform s.helperMax
def helperLetter (TH : ℕ) := letter (σ.jet t) TH s.helperEnvelope

theorem helperLetter_pos (hTH : 0 < TH) : 0 < s.helperLetter TH :=
  letter_pos hTH (uniform_pos _)

theorem helperLetter_le (p : Sample t) (TH : ℕ) :
    letter (σ.jet t) TH (s.helperMax p) ≤ s.helperLetter TH :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_uniform s.helperMax p))

theorem envelope_charged : Charged t (dataHeight t) (s.helperEnvelope^σ.m) := by
  have ht := Nat.zero_lt_of_lt s.ready.value_gt_one
  refine Charged.uniform_word s.helperMax ht ?_
  intro p
  rw [← s.ready.total]
  exact (s.helper p).charged ht s.ready.budget σ.helper_pos σ.helper_large

theorem word_bounds (hTA : Charged t (dataHeight t) TA)
    (hTH : Charged t (dataHeight t) (TH^σ.m)) :
    WordBounds t (dataHeight t) σ.D σ.C (σ.guaranteedPower t)
      (s.lowLetter TA * (s.helperLetter TH)^σ.m)
      (s.highLetter TA * (s.helperLetter TH)^σ.m) :=
  s.center.letter_bounds_at_height (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.zero_lt_of_lt s.ready.value_gt_one) s.ready.bits_gt_one s.ready.budget
    σ.target_large s.ready.total s.ready.exponential s.ready.word hTA hTH s.envelope_charged

def Tests (V TA TH : ℕ) (z : ℝ) : Prop :=
  2*expense V z σ.m (log (s.highLetter TA)) (log (s.helperLetter TH)) <
      ∑ p ∈ samplePrimes t, log p ∧
  xi σ.D ∈ Set.Ioo (0:ℝ) 1 ∧
  expense V z σ.m (log (s.lowLetter TA)) (log (s.helperLetter TH)) <
    (1-xi σ.D)*log (σ.guaranteedPower t)

theorem tests {τ W K : ℝ} (z : Tuned σ j g τ W K) (b : σ.BankReady t j g)
    (hf : σ.expenseFloor ≤ bits t) {S : Type} [Fintype S] (hs : Fintype.card S = 9) :
    s.Tests (Fintype.card S) b.mainBound b.auxBound
      (∑ _ : S, log (Fintype.card (σ.SiteData b.Wire t m n))) := by
  obtain ⟨ha,hb⟩ := z.charges s.ready b.grid
    (le_refl b.mainBound) (le_refl b.auxBound)
  have hl := s.lowLetter_pos b.mainBound_pos
  have hh := s.highLetter_pos b.mainBound_pos
  have hd := s.helperLetter_pos b.auxBound_pos
  have hsize : Fintype.card (σ.SiteData b.Wire t m n) ≤ 2^((σ.siteRate 18+1) * dataHeight t) := by
    have h := site_card b.wire_bound s.sizes.tag s.sizes.base s.sizes.probe_card
    rw [Nat.mul_comm 18] at h
    exact h
  have hth : expenseThreshold (Fintype.card S) (σ.siteRate 18) σ.m σ.D σ.C ≤ bits t := by
    rw [hs]
    exact hf
  exact expense_tests (s.word_bounds ha hb) s.ready.value_gt_one z.m_pos σ.divisor
    (Nat.mul_pos hl (Nat.pow_pos hd)) (Nat.mul_pos hh (Nat.pow_pos hd)) hth
    (volume_le (fun _ : S => σ.SiteData b.Wire t m n) (fun _ => hsize))
    (expense_factor hl hd σ.m).le (expense_factor hh hd σ.m).le

end Singmaster.Products.Plan.Family
