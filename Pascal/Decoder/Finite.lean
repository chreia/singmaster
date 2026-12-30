module

public import Pascal.Decoder.Restore

/-!
# Reduction to common rectangle identities at large primes

On each fixed admissible plan, a pair of representatives supplies
one decoder in every sufficiently large characteristic.
The threshold in the binomial value may be chosen after the plan.
-/

@[expose] public section

namespace Singmaster.Decoder

open Products (Plan bits)

variable {t n m n' m' D U : ℕ} {h : Left t n m} {h' : Left t n' m'}

/-- Availability of the same target and helper identities at every
sufficiently large prime. The field can be chosen after the prime. -/
def Available (σ : Plan) (h : Left t n m) (h' : Left t n' m') : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ (K : Type) [Field K] [CharP K p] (ι : Type) [DecidableEq ι] [Fintype ι],
    Fintype.card ι = σ.blocks →
    ∃ Φ : Planned σ ι K p t m m', PlannedBundle σ h h' Φ

theorem Available.at_prime {σ : Plan} (a : Available σ h h') :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
      ∃ Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m', PlannedBundle σ h h' Φ := by
  obtain ⟨p₀,hp₀⟩ := a
  exact ⟨p₀, fun p _ hp => hp₀ p hp (ZMod p) (Fin σ.blocks) (Fintype.card_fin _)⟩

/-- The three restrictions on the fixed ordinary costs. -/
structure Compatible (σ : Plan) (D U : ℕ) : Prop where
  divisor : σ.D = D + 382
  channel : 4 * U + 2 * σ.D + 8 ≤ σ.C
  weight : 20 * U ≤ σ.e

theorem Compatible.available {σ : Plan} (s : Compatible σ D U) (ready : σ.Ready t)
    (hw : WindowPairs D U h h') (hm : m ≤ m') :
    Available σ h h' :=
  plan_bundle ready hw hm s.divisor s.channel s.weight

theorem Compatible.eventually_available {σ : Plan} (s : Compatible σ D U)
    {t n m n' m' : ℕ → ℕ}
    (hg : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, B ≤ m i)
    (hmm : ∀ i, m i < m' i)
    (hn : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, m i ^ B < n i)
    (hn' : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, m' i ^ B < n' i)
    (h : ∀ i, Left (t i) (n i) (m i)) (h' : ∀ i, Left (t i) (n' i) (m' i))
    (hw : ∃ I : ℕ, ∀ i ≥ I, WindowPairs D U (h i) (h' i))
    (B : ℕ) :
    ∃ I : ℕ, ∀ i ≥ I,
      B ≤ bits (t i) ∧ σ.Prepared (h i) (h' i) ∧ Available σ (h i) (h' i) := by
  obtain ⟨I,hI⟩ := σ.eventually_prepared hg hmm hn hn' h h' B
  obtain ⟨J,hJ⟩ := hw
  refine ⟨max I J, fun i hi => ?_⟩
  obtain ⟨hb,hp⟩ := hI i (by omega)
  exact ⟨hb,hp,s.available hp.ready (hJ i (by omega)) (hmm i).le⟩

theorem pair_exclusion (hex : ∀ D U, ∃ σ : Plan, Compatible σ D U ∧
    ∃ B : ℕ, ∀ {t n m n' m' : ℕ} (h : Left t n m) (h' : Left t n' m'), m < m' →
      B ≤ bits t → σ.Prepared h h' → Available σ h h' → False) :
    PairExclusion := by
  intro D U t n n' m m' hg hmm hn hn' h h' hw
  obtain ⟨σ,hs,B,hB⟩ := hex D U
  obtain ⟨I,hI⟩ := hs.eventually_available hg hmm hn hn' h h' hw B
  obtain ⟨hb,hp,ha⟩ := hI I le_rfl
  exact hB (h I) (h' I) (hmm I) hb hp ha

end Singmaster.Decoder
