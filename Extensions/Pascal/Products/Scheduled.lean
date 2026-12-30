module

public import Pascal.Products.Plan

/-!
# Ordinary construction along a sparse pair

One bound on the smaller width and both separation exponents gives
every ordinary estimate at the chosen block and height scales.
-/

@[expose] public section

namespace Singmaster.Products

namespace Plan

variable {t n n' m m' B : ℕ} {h : Left t n m} {h' : Left t n' m'} (σ : Plan)

def labels (m : ℕ) := m/σ.r + 1
def side (m : ℕ) := m + m/σ.r

noncomputable def target (h : Left t n m) (h' : Left t n' m') :
    Centers (σ.labels m) (σ.labels m') :=
  targetGrid h h' (Nat.div_le_self m σ.r) (Nat.div_le_self m' σ.r) ℤ

abbrev Sample (t : ℕ) := ↥(samplePrimes t)

structure Prepared (h : Left t n m) (h' : Left t n' m') : Prop where
  ready : σ.Ready t
  ordinary : OrdinarySystem h h' σ.r 12 σ.helper σ.e σ.blocks σ.errors
    (σ.power t) (σ.jet t) σ.C σ.D σ.a σ.P

theorem prepare (h : Left t n m) (h' : Left t n' m') (hmm : m ≤ m')
    (hm : σ.threshold B ≤ m) (hf : m^(σ.threshold B) ≤ n) (hf' : m'^(σ.threshold B) ≤ n') :
    B ≤ bits t ∧ σ.Prepared h h' := by
  obtain ⟨ho,hB,hr⟩ := σ.threshold_le h hm
  have he : ordinaryThreshold σ.r 12 σ.e σ.helper ≤ σ.threshold B := le_max_left _ _
  exact ⟨hB,hr,ordinary_system h h' hmm σ.weight σ.target_degree
    σ.window_target σ.window_weight ho ((Nat.pow_le_pow_right h.1.1 he).trans hf)
    ((Nat.pow_le_pow_right h'.1.1 he).trans hf') hr.budget hr.schedule.jet_window⟩

theorem eventually_prepared {t n m n' m' : ℕ → ℕ}
    (hg : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, B ≤ m i)
    (hmm : ∀ i, m i < m' i)
    (hn : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, m i ^ B < n i)
    (hn' : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, m' i ^ B < n' i)
    (h : ∀ i, Left (t i) (n i) (m i)) (h' : ∀ i, Left (t i) (n' i) (m' i))
    (B : ℕ) :
    ∃ I : ℕ, ∀ i ≥ I, B ≤ bits (t i) ∧ σ.Prepared (h i) (h' i) := by
  obtain ⟨I, hi⟩ := hg (σ.threshold B)
  obtain ⟨J, hj⟩ := hn (σ.threshold B)
  obtain ⟨K, hk⟩ := hn' (σ.threshold B)
  refine ⟨max I (max J K), ?_⟩
  intro i him
  exact σ.prepare (h i) (h' i) (hmm i).le (hi i (by omega))
    (hj i (by omega)).le (hk i (by omega)).le

namespace Prepared

variable {σ} (s : σ.Prepared h h')

include s

theorem shape :
    OrdinaryShape (σ.labels m) (σ.labels m') (σ.side m) (σ.side m') σ.e σ.blocks
      σ.errors (σ.power t) (σ.jet t) σ.C σ.D σ.ratio := s.ordinary.2.1

theorem sizes :
    AlphabetSizes (σ.labels m) (σ.labels m') (σ.side m) (σ.side m') σ.e σ.blocks
      (σ.power t) (σ.jet t) σ.C σ.D (dataHeight t) :=
  s.shape.sizes (label_le_height h _) (label_le_height h' _) s.ready.jet_le
    s.ready.ratio_fit s.ready.exponential

theorem center :
    OrdinaryTarget (σ.target h h') (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D σ.a t := s.ordinary.2.2.1

end Prepared

end Plan

end Singmaster.Products
