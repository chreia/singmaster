module

public import Wide.Growing.Witness
public import Wide.FixedWide.Main

/-!
# Agreement at every sufficiently large prime

The prime is chosen after the two rows and the transport parameters.
Its lower bound can absorb both the contact and polarization thresholds.
-/

@[expose] public section
namespace Singmaster.Growing

open Products FixedWide
open Products.Plan.BankReady (Channels)
open Polarization (Signs)
open Polarization.Witt (Extension Polarizes Scalar)
open Decoder (Coded Admits Planned)
open Contact.Elimination (contactBudget)

variable {σ : Plan} {t n m N k a c D p : ℕ} {h : Left t n m}
    {A : Channels σ → Inputs a → ℤ}

theorem coded [Fact p.Prime] (s : Prepared σ k a h) (H : Left t N k)
    (hA : Signs A) (hc : 1000*(c+σ.D+1) ≤ σ.C) (hq : σ.channelCost ≤ σ.Q)
    (hsep : m/σ.r < p) (hU : Units σ c p (s.main H))
    {T : Scalar (Inputs a) (ZMod p) →ₗ[ZMod p] Scalar (Channels σ) (ZMod p)}
    (hp : Polarizes A (bracket σ t c*p) (aperture σ t) p T) :
    ∃ Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m (k*a), Coded (s.family H hA) Φ := by
  have hx : Function.Injective ((s.main H).ordinary (ZMod p)).x :=
    Decoder.target_separated h s.window.le hsep
  have hM : σ.labels m ≤ σ.side m := by
    unfold Plan.labels Plan.side
    have := h.1.1
    omega
  have hm : 0 < σ.side m := Nat.add_pos_left h.1.1 _
  have hn : 0 < k*a := Nat.zero_lt_of_lt s.lower
  have hn' : 0 < σ.side (k*a) := Nat.add_pos_left hn _
  let _ : Fintype (Subtype (firstRows (σ.side m) (σ.side (k*a)) σ.e σ.blocks (σ.power t) σ.D)) :=
    (Decoder.firstRows_finite σ.blocks (σ.power t) σ.D hm hn' σ.weight).fintype
  let _ : Fintype (Subtype (secondRows (σ.side m) (σ.side (k*a)) σ.e σ.blocks (σ.power t) σ.C)) :=
    (Decoder.secondRows_finite σ.blocks (σ.power t) σ.C hm hn' σ.weight).fintype
  obtain ⟨V,ht,hh⟩ := hU.witness s.ready hc hx hM hn s.labels s.side hp
  exact Decoder.coded_of_rows (s.family H hA) V ht (fun ℓ => hh (s.aux H ℓ))
    (packet_size σ t p) (channel_size s.ready hq p)

theorem available (s : Prepared σ k a h) (H : Left t N k)
    (hk : 2 ≤ k) (hm : contactFloor k ≤ σ.side m) (hA : Signs A)
    (hD : 6*contactBudget+6 ≤ D) (hd : σ.D = D+382)
    (hL : Decoder.ordinaryScale D ≤ σ.e) (hcap : blockCap k D ≤ c)
    (hc : 1000*(c+σ.D+1) ≤ σ.C) (hq : σ.channelCost ≤ σ.Q)
    (he : Extension A (bracket σ t c) (aperture σ t)) :
    Admits (s.family H hA) := by
  obtain ⟨P,hP⟩ := he
  let R := Grid.transferThreshold contactBudget (σ.side m) k n N
  refine ⟨max (max P R) (max (m/σ.r) (3200*3200)),?_⟩
  intro p _ hp
  simp only [max_lt_iff] at hp
  obtain ⟨T,hT⟩ := hP p hp.1.1.le
  refine coded s H hA hc hq hp.2.1 ?_ hT
  intro b
  rw [hd]
  exact normalized_window h H s.window.le hk hm hp.1.2 hp.2.2.le hD hcap hL
    (time_pos σ t) (joint_le_time σ t) a b

end Singmaster.Growing
