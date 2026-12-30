module

public import Wide.Growing.Transport.Main
public import Pascal.Transport.ScheduledDecoder

/-!
# A common decoder for a family of signed centers

The ordinary rows have four coordinates. The offset on an output mask
is specified independently in every packet channel.
-/

@[expose] public section
noncomputable section

namespace Singmaster.Decoder

open Products (Plan castMatrix)
open Products.Plan (Sample)
open Products.Plan.BankReady (Label Channels)
open Rectangle (actual ideal raw interpolation primary difference)
open Transport (Mask)
open Packet (packetBank)

variable {σ : Plan} {t m n p : ℕ} [Fact p.Prime]

def offset {Λ S ι : Type} (z : Λ → Channel ι → ℤ) (base : S → Mask) :
    Λ → Channel ι → S → Mask :=
  fun l j b => Mask.central (z l j) * base b

structure Coded (s : σ.Family t m n)
    (Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m n) : Prop where
  target : ∀ {I O R S : Type} (input : I → R) (output : O → S) (source : R → Mask)
      (base : S → Mask) (Z : Label σ m n → Channels σ → Matrix O I ℤ)
      (c : Label σ m n → Channels σ → ZMod p),
    let z := s.target.point
    let F := interpolation (σ.labels m) (σ.labels n) (σ.jet t)
    Φ.Target (base ∘ output)
      (packetBank p (σ.channelCost*σ.packet t*p) (σ.packet t*p) (ZMod p)
        input output source (offset s.mainShift base) Z c) σ.errors
      (actual (ZMod p) z F
        (primary (σ.side m) (σ.side n) σ.e σ.blocks (σ.power t) σ.C σ.D) (σ.jet t))
      (ideal (ZMod p) z F (σ.jet t))
  helper : ∀ (ℓ : Sample t) {I O R S : Type} (input : I → R) (output : O → S)
      (source : R → Mask) (base : S → Mask) (Z : Label σ m n → Channels σ → Matrix O I ℤ)
      (c : Label σ m n → Channels σ → ZMod p),
    let w := (s.auxiliary ℓ).point
    let F := interpolation (σ.labels m) (σ.labels n) (σ.jet t)
    Φ.Helper (base ∘ output)
      (packetBank p (σ.channelCost*σ.packet t*p) (σ.packet t*p) (ZMod p)
        input output source (offset (s.auxShift ℓ) base) Z c) σ.errors
      (actual (ZMod p) w F (difference (σ.side m) (σ.side n) σ.e σ.blocks σ.errors
        (σ.power t) (σ.jet t) σ.C σ.D) (σ.jet t))

def Admits (s : σ.Family t m n) : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∃ Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m n, Coded s Φ

theorem Admits.large {s : σ.Family t m n} (a : Admits s) (B : ℕ) (r : ℝ) :
    ∃ p : ℕ, ∃ hp : p.Prime, B < p ∧ r < Real.log p ∧
      let _ : Fact p.Prime := ⟨hp⟩
      ∃ Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m n, Coded s Φ := by
  obtain ⟨p₀,hp₀⟩ := a
  obtain ⟨b,hb⟩ := exists_nat_gt (Real.exp r)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max (max p₀ B + 1) b)
  have hp₁ := max_le_iff.mp hp
  have hp₂ := max_le_iff.mp ((Nat.succ_le_iff.mp hp₁.1).le)
  let _ : Fact p.Prime := ⟨hprime⟩
  refine ⟨p,hprime,by omega,?_,hp₀ p (by omega)⟩
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mpr
    (hb.trans_le (Nat.cast_le.mpr hp₁.2))

def restoreProbeWide (s : σ.Family t m n) (Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m n) :
    ProbeOperator σ (Fin σ.blocks) (ZMod p) p t m n :=
  Φ.project (castMatrix (ZMod p) (raw s.target.point
    (primary (σ.side m) (σ.side n) σ.e σ.blocks (σ.power t) σ.C σ.D) (σ.jet t)))

end Singmaster.Decoder
