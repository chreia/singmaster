module

public import Pascal.Transport.Concrete
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Target and helper on the same finite path

The matrices depend on integer data alone. The cost and compatibility
theorems below the construction specialize them to a certificate field.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Hermite

structure Route (D L q n : ℕ) where
  radius : Fin (n+1) → ℕ
  aperture : Fin n → ℕ
  pos : 0 < D
  divides : ∀ i : Fin n,
    order (nodes L (aperture i)) (q / aperture i) (radius i.castSucc) (radius i.succ) ∣ D
  spacing : ∀ i : Fin n,
    Spacing (aperture i) (nodes L (aperture i)) (radius i.castSucc) (radius i.succ)

namespace Route

variable {D L q n v w ℓ W A p a B : ℕ} (R : Route D L q n)

def first := R.radius 0
def last := R.radius (Fin.last n)
def listAt (i : Fin (n+1)) := canonical D (R.radius i)

def denom := ∏ i, (denAt L q (R.aperture i))^10

def auxDen (v : ℕ) := ∏ i, pairedSize (denAt L q (R.aperture i)) (denAt L q v)

def bits (b : Fin n → ℕ) :=
  ∑ i, expansionBits (nodes L (R.aperture i)) (q / R.aperture i) (b i)

def rate (W : ℕ) := ∑ i, expandRate (lossConst L W) (R.aperture i)

def main : Layer (Fin D) (Fin D) R.denom :=
  Layer.chain n (fun i => (denAt L q (R.aperture i))^10)
    (fun i => fixedStep (lineAt L q (R.aperture i)) R.pos (R.divides i))

def helper (ℓ v w : ℕ) (c : Mask) (X : Fin (n+1) → Fin D → Mask) :
    Layer (bufferAt L q v w × Fin D) (bufferAt L q v w × Fin D) (R.auxDen v) :=
  Layer.chain n (fun i => pairedSize (denAt L q (R.aperture i)) (denAt L q v))
    (fun i => fixedHelper (lineAt L q (R.aperture i)) (lineAt L q v)
      ℓ w R.pos (R.divides i) c (X i.castSucc) (X i.succ))

theorem denom_dvd (v : ℕ) : R.denom ∣ R.auxDen v :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => denAt_dvd_paired L q (R.aperture i) v

theorem denom_coprime (hℓ : ℓ.Prime) (hu : ∀ i, nodes L (R.aperture i) < ℓ) :
    ℓ.Coprime R.denom :=
  Nat.Coprime.prod_right fun i _ => (denAt_coprime q hℓ (hu i)).pow_right _

theorem auxDen_coprime (hℓ : ℓ.Prime) (hu : ∀ i, nodes L (R.aperture i) < ℓ)
    (hv : nodes L v < ℓ) : ℓ.Coprime (R.auxDen v) := by
  apply Nat.Coprime.prod_right
  intro i _
  rw [pairedSize_eq]
  exact ((denAt_coprime q hℓ (hu i)).pow_right _).mul_right
    ((denAt_coprime q hℓ hv).pow_right _)

theorem rate_eq (W : ℕ) :
    R.rate W = ((10*lossConst L W+528 : ℕ) : ℚ) * ∑ i, (1:ℚ)/R.aperture i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by rw [expandRate, ← mul_div_assoc, mul_one])

variable [Fact p.Prime]

theorem estimate (hu : ∀ i, PacketScale L q A W p (R.aperture i)) {b : Fin n → ℕ}
    (hb : ∀ i, 2+nodes L (R.aperture i)+R.radius i.succ ≤ 2^(b i)) (g : Mask) :
    Estimate (fun x => packetMap p L q A (g*x)) (canonical D R.first) (canonical D R.last)
      R.main (R.bits b) (R.rate W) :=
  Estimate.chain (h := fun i => expansionBits (nodes L (R.aperture i)) (q/R.aperture i) (b i))
    (t := fun i => expandRate (lossConst L W) (R.aperture i)) R.listAt
    (fun i => concrete_step R.pos (R.divides i) (R.spacing i) (hu i) (hb i) g)

theorem translated (hu : ∀ i, PacketScale L q A W p (R.aperture i)) {b : Fin n → ℕ}
    (hb : ∀ i, 2+nodes L (R.aperture i)+R.radius i.succ ≤ 2^(b i)) (g : Mask) :
    Estimate (packetMap p L q A)
      (fun i => g * canonical D R.first i) (fun i => g * canonical D R.last i)
      R.main (R.bits b) (R.rate W) :=
  Estimate.translate g (R.estimate hu hb g)

theorem simulate (hu : ∀ i, PacketScale L q A W p (R.aperture i))
    (hv : PacketScale L q A W p v) (hr : Room v (nodes L v) w ℓ a)
    (hℓ : 0 < ℓ) (ha : ∀ i, 2*ℓ^2+nodes L (R.aperture i) ≤ a)
    {b : Fin n → ℕ} (hb : ∀ i, 2+nodes L (R.aperture i)+ℓ^2 ≤ 2^(b i))
    (hB : 2+nodes L v+Word.repairRadius ℓ a ≤ 2^B) (c : Mask)
    {X : Fin (n+1) → Fin D → Mask}
    (hX : ∀ i, Replacement ℓ a (X i) (fun j => c * R.listAt i j)) :
    Layer.Compatible ℓ (Layer.copies (bufferAt L q v w) R.main) (R.helper ℓ v w c X) ∧
    Estimate (packetMap p L q A) (buffered (nodes L v) (q/v) w (X 0))
      (buffered (nodes L v) (q/v) w (X (Fin.last n))) (R.helper ℓ v w c X)
      (R.bits b + n * (22 * repairBits (nodes L v) (q/v) B))
      (R.rate W + n * (22 * repairRate (lossConst L W) v)) := by
  have hh := fun i => concrete_helper R.pos (R.divides i) (R.spacing i) hr
    (hu i) hv hℓ (ha i) (hb i) hB c (hX i.castSucc) (hX i.succ)
  refine ⟨Layer.Compatible.copies_chain (fun i => (hh i).1),?_⟩
  have he := Estimate.chain
    (d := fun i => pairedSize (denAt L q (R.aperture i)) (denAt L q v))
    (R := fun i => fixedHelper (lineAt L q (R.aperture i)) (lineAt L q v)
      ℓ w R.pos (R.divides i) c (X i.castSucc) (X i.succ))
    (h := fun i => expansionBits (nodes L (R.aperture i)) (q/R.aperture i) (b i)
      + 22*repairBits (nodes L v) (q/v) B)
    (t := fun i => expandRate (lossConst L W) (R.aperture i)
      + 22*repairRate (lossConst L W) v)
    (fun i => buffered (nodes L v) (q/v) w (X i)) (fun i => (hh i).2)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, Nat.cast_id] using! he

end Route
end Singmaster.Transport
