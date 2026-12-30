module

public import Pascal.Products.ChannelCharges

/-!
# A simultaneous family of helper rectangles

The entire prime set uses the same rows and retains its rational rank.
The auxiliary centers satisfy the inner cap, and the entry bounds are
uniform over the set before any subsampling.
-/

@[expose] public section

namespace Singmaster.Products.Plan

variable {σ : Plan} {t n n' m m' : ℕ} {h : Left t n m} {h' : Left t n' m'}

abbrev Probes (σ : Plan) (t m m' : ℕ) :=
  Probe (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D

namespace Prepared

variable (s : σ.Prepared h h')

include s

theorem sample_many : bits t ^ 3 ≤ (samplePrimes t).card :=
  samplePrimes_many (Nat.zero_lt_of_lt s.ready.value_gt_one) s.ready.bits_large

theorem sample_nonempty : Nonempty (Sample t) := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp
    ((Nat.pow_pos (Nat.zero_lt_of_lt s.ready.bits_gt_one)).trans_le s.sample_many)
  exact ⟨⟨p,hp⟩⟩

theorem modulus (p : Sample t) :
    bits t ≤ p.val^2 ∧ p.val^2 ≤ bits t ^ 12 ∧ (p.val^2).Coprime t :=
  sample_modulus s.ready.bits_large p.property

noncomputable def auxiliary (p : Sample t) : Centers (σ.labels m) (σ.labels m') :=
  helperGrid h h' (Nat.div_le_self m σ.r) (Nat.div_le_self m' σ.r) ℤ
    ((Nat.succ_pos _).trans_le (s.modulus p).1) (s.modulus p).2.2

theorem helper (p : Sample t) :
    OrdinaryHelper (σ.target h h') (s.auxiliary p) (σ.side m) (σ.side m') σ.e
      σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D σ.helper t (p.val^2) :=
  s.ordinary.2.2.2 (p.val^2) (s.modulus p).1 (s.modulus p).2.1 (s.modulus p).2.2

theorem target_cap (i : Fin (σ.labels m) × Fin (σ.labels m')) (j : Fin 4) :
    ((σ.target h h').point i j).natAbs + 1 < 2^(depth t σ.v) :=
  coordinate_cap (Nat.zero_lt_of_lt s.ready.value_gt_one) s.ready.target_fit
    σ.target_depth (s.center.coordinates i j)

theorem helper_cap (p : Sample t) (i : Fin (σ.labels m) × Fin (σ.labels m')) (j : Fin 4) :
    ((s.auxiliary p).point i j).natAbs + 1 < 2^(depth t σ.inner) :=
  coordinate_cap (Nat.zero_lt_of_lt s.ready.value_gt_one) s.ready.depth_fit
    σ.helper_depth ((s.helper p).coordinates i j)

noncomputable abbrev probeFintype : Fintype (σ.Probes t m m') :=
  @Fintype.ofFinite _ s.shape.finite

variable [Fintype (σ.Probes t m m')]

noncomputable def helperMax (p : Sample t) : ℕ :=
  (s.auxiliary p).ordinaryMax (σ.side m) (σ.side m') σ.e σ.blocks σ.errors
    (σ.power t) (σ.jet t) σ.C σ.D

noncomputable def helperEnvelope := uniform s.helperMax

theorem helperMax_le (p : Sample t) : s.helperMax p ≤ s.helperEnvelope :=
  le_uniform s.helperMax p

theorem helperEnvelope_pos : 0 < s.helperEnvelope := uniform_pos _

theorem helper_charged (p : Sample t) :
    Charged t (dataHeight t) ((s.helperMax p)^σ.m) := by
  rw [← s.ready.total]
  exact (s.helper p).charged (Nat.zero_lt_of_lt s.ready.value_gt_one)
    s.ready.budget σ.helper_pos σ.helper_large

theorem envelope_charged :
    Charged t (dataHeight t) (s.helperEnvelope^σ.m) :=
  Charged.uniform_word s.helperMax (Nat.zero_lt_of_lt s.ready.value_gt_one) s.helper_charged

end Prepared

end Singmaster.Products.Plan
