module

public import Pascal.Transport.Chain
public import Pascal.Hermite.Scale

/-!
# Hermite layers with explicit aperture and degree bounds
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Module Hermite Packet

variable {L q p A W u m M D b B v a ℓ w : ℕ}

abbrev denAt (L q u : ℕ) := den (nodes L u) (q/u)
abbrev lineAt (L q u : ℕ) := layer (nodes L u) (q/u)
abbrev bufferAt (L q v w : ℕ) := Alphabet (nodes L v) (q/v) w

def lineError (p L q A W u : ℕ) [Fact p.Prime] :=
  lossConst L W * (nodes L u * (q/u) * Fintype.card (Allowed p (L*q*p) (A*p))) / u

structure PacketScale (L q A W p u : ℕ) : Prop where
  pos : 0 < u
  order : u ≤ q
  inverse : W ≤ u
  lower : q ≤ W*A
  upper : A ≤ L*q
  nodes_le : nodes L u ≤ p

theorem denAt_coprime (q : ℕ) (hℓ : ℓ.Prime) (hu : nodes L u < ℓ) :
    ℓ.Coprime (denAt L q u) := den_coprime hℓ hu

theorem denAt_dvd_paired (L q u v : ℕ) :
    denAt L q u ^ 10 ∣ pairedSize (denAt L q u) (denAt L q v) := by
  rw [pairedSize_eq]
  exact dvd_mul_right _ _

theorem lineAt_reduces (ℓ L q u : ℕ) : Reduces ℓ (lineAt L q u) :=
  reduces_of_congruent (fun _ _ h => Hermite.compatible _ _ h)

variable [Fact p.Prime]

abbrev packetMap (p L q A : ℕ) [Fact p.Prime] := maskSection p (L*q*p) (A*p)

theorem PacketScale.cost (hs : PacketScale L q A W p u) (B : ℕ) :
    LineCost (packetMap p L q A) (lineAt L q u) B
      (lineHeight (nodes L u) (q/u) B) (lineError p L q A W u) :=
  scaled_lineCost B hs.pos hs.order hs.inverse hs.lower hs.upper hs.nodes_le

theorem lineError_mul (p L q A W u : ℕ) [Fact p.Prime] :
    u * lineError p L q A W u ≤ lossConst L W *
      (nodes L u * (q/u) * finrank (ZMod p) (Allowed p (L*q*p) (A*p) → ZMod p)) := by
  rw [Module.finrank_pi]
  exact Nat.mul_div_le _ _

theorem concrete_step (hp : 0 < D) (hd : order (nodes L u) (q/u) m M ∣ D)
    (hs : Spacing u (nodes L u) m M) (hu : PacketScale L q A W p u)
    (hb : 2+nodes L u+M ≤ 2^b) (g : Mask) :
    Estimate (fun x => packetMap p L q A (g*x)) (canonical D m) (canonical D M)
      (fixedStep (lineAt L q u) hp hd) (expansionBits (nodes L u) (q/u) b)
      (expandRate (lossConst L W) u) :=
  estimate_step hp hd hs ((hu.cost M).translate g) (lineError_mul _ _ _ _ _ _) hb

theorem concrete_assistance (hℓ : 0 < ℓ) (ha : 2*ℓ^2+nodes L u ≤ a)
    (hu : PacketScale L q A W p u) (hv : PacketScale L q A W p v) :
    Assistance (packetMap p L q A) ℓ a (lineAt L q u) (lineAt L q v)
      (lineHeight (nodes L u) (q/u) (ℓ^2)) (lineError p L q A W u)
      (lineHeight (nodes L v) (q/v) (Word.repairRadius ℓ a)) (lineError p L q A W v) :=
  ⟨hℓ,ha,lineAt_reduces _ _ _ _,hu.cost _,Hermite.neutral _ _ _,hv.cost _⟩

theorem concrete_helper (hp : 0 < D) (hd : order (nodes L u) (q/u) m M ∣ D)
    (hs : Spacing u (nodes L u) m M) (hr : Room v (nodes L v) w ℓ a)
    (hu : PacketScale L q A W p u) (hv : PacketScale L q A W p v)
    (hℓ : 0 < ℓ) (ha : 2*ℓ^2+nodes L u ≤ a)
    (hb : 2+nodes L u+ℓ^2 ≤ 2^b) (hB : 2+nodes L v+Word.repairRadius ℓ a ≤ 2^B)
    (c : Mask) {A' B' : Fin D → Mask}
    (hA : Replacement ℓ a A' (fun i => c * canonical D m i))
    (hB' : Replacement ℓ a B' (fun i => c * canonical D M i)) :
    Layer.Compatible ℓ (Layer.copies (bufferAt L q v w) (fixedStep (lineAt L q u) hp hd))
      (fixedHelper (lineAt L q u) (lineAt L q v) ℓ w hp hd c A' B') ∧
    Estimate (packetMap p L q A)
      (buffered (nodes L v) (q/v) w A') (buffered (nodes L v) (q/v) w B')
      (fixedHelper (lineAt L q u) (lineAt L q v) ℓ w hp hd c A' B')
      (expansionBits (nodes L u) (q/u) b + 22 * repairBits (nodes L v) (q/v) B)
      (expandRate (lossConst L W) u + 22*repairRate (lossConst L W) v) :=
  estimate_helper hp hd hs hr (concrete_assistance hℓ ha hu hv)
    (lineError_mul _ _ _ _ _ _) (lineError_mul _ _ _ _ _ _) hb hB c hA hB'

end Singmaster.Transport
