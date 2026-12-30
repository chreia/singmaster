module

public import Pascal.Transport.ScheduledBank

/-!
# Families of centers with a separate integer shift in each channel

The four ordinary coordinates control the polynomial rows. Each transport
channel may take its shift from a different integral combination of auxiliary
coordinates. Only the two size bounds and a congruence enter the transport.
-/

@[expose] public section

namespace Singmaster.Products.Plan

open BankReady (Label Channels)

structure Family (σ : Plan) (t m n : ℕ) where
  target : Centers (σ.labels m) (σ.labels n)
  auxiliary : Sample t → Centers (σ.labels m) (σ.labels n)
  mainShift : Label σ m n → Channels σ → ℤ
  auxShift : Sample t → Label σ m n → Channels σ → ℤ
  ready : σ.Ready t
  shape : OrdinaryShape (σ.labels m) (σ.labels n) (σ.side m) (σ.side n) σ.e σ.blocks
    σ.errors (σ.power t) (σ.jet t) σ.C σ.D σ.ratio
  sizes : AlphabetSizes (σ.labels m) (σ.labels n) (σ.side m) (σ.side n) σ.e σ.blocks
    (σ.power t) (σ.jet t) σ.C σ.D (dataHeight t)
  center : OrdinaryTarget target (σ.side m) (σ.side n) σ.e σ.blocks σ.errors
    (σ.power t) (σ.jet t) σ.C σ.D σ.a t
  helper : ∀ p : Sample t, OrdinaryHelper target (auxiliary p) (σ.side m) (σ.side n) σ.e
    σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D σ.helper t (p.val^2)
  main_cap : ∀ i j, (mainShift i j).natAbs ≤ 2^(depth t σ.v)
  aux_cap : ∀ ℓ i j, (auxShift ℓ i j).natAbs ≤ 2^(depth t σ.inner)
  shift_congruent : ∀ ℓ i j, auxShift ℓ i j ≡ mainShift i j [ZMOD (↑(ℓ.val^2 : ℕ) : ℤ)]

namespace Family

variable {σ : Plan} {t m n : ℕ} (s : Family σ t m n)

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

end Family
end Singmaster.Products.Plan
