module

public import Pascal.Packet.EndpointBank

/-!
# Integral wire bounds and congruences at the sampled primes
-/

@[expose] public section

namespace Singmaster.Transport.Pass

open Singmaster.Packet Fintype

variable {D L q o n c p A ℓ a b B : ℕ} {Λ : Type*} {s t : ℚ}
    (P : Pass D L q o n) (R : Route D L q c) (ι : Type*)
    (hi : R.first^4 ∣ D) [Fact p.Prime] {z w : Λ → Fin 4 → ℤ}

theorem target_height
    (hp : Estimate (packetMap p L q A) (Subtype.val ∘ P.read hi) P.start
      (P.common R) a t)
    (ht : ∀ y : ℤ, y.natAbs ≤ P.middle.last →
      Estimate (packetMap p L q A) P.start (P.finish y) (P.target y) b s)
    (hb : P.helperDen ≤ 2^B)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last)
    (l : Λ) (j : ι × Fin 4) :
    (P.targetLayers R ι z l j).Height (2^(a+(b+B))) :=
  pathLayer_height (P := fun _ => P.common R)
    (T := enlarge (P.plainLayers ι z) P.denominator_dvd P.helperDen_pos)
    (fun _ => hp.floor.height) (enlarge_height (T := P.plainLayers ι z)
      (fun l j => (ht _ (hz l j.2)).floor.height) _ _ hb) l j

theorem helper_height
    (hp : Estimate (packetMap p L q A) (Subtype.val ∘ P.read hi) P.start
      (P.common R) a t)
    (hh : P.AtHelper p A ℓ B s)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last)
    (hw : ∀ l j, (w l j).natAbs ≤ P.middle.first)
    (he : ∀ l j, w l j ≡ z l j [ZMOD (↑(ℓ^2 : ℕ) : ℤ)])
    (l : Λ) (j : ι × Fin 4) :
    (P.helperLayers R ι ℓ z w l j).Height (2^(a+B)) :=
  pathLayer_height (P := fun _ => P.common R) (T := P.individualHelpers ι ℓ z w)
    (fun _ => hp.floor.height)
    (fun l j => (hh _ _ (hz l j.2) (hw l j.2) (he l j.2)).2.floor.height) l j

variable [Fintype ι]

theorem helper_congruent (hc : ℓ.Coprime P.targetDen) (hh : P.AtHelper p A ℓ B s)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last)
    (hw : ∀ l j, (w l j).natAbs ≤ P.middle.first)
    (he : ∀ l j, w l j ≡ z l j [ZMOD (↑(ℓ^2 : ℕ) : ℤ)])
    (l : Λ) (y x : P.Wires ι) :
    P.helperNum R ι ℓ z w l y x ≡ P.targetNum R ι z l y x [ZMOD (ℓ : ℤ)] :=
  P.congruent R ι hc (fun l j => (hh _ _ (hz l j) (hw l j) (he l j)).1) l y x

variable [DecidableEq ι]

theorem target_entry
    (hp : Estimate (packetMap p L q A) (Subtype.val ∘ P.read hi) P.start
      (P.common R) a t)
    (ht : ∀ y : ℤ, y.natAbs ≤ P.middle.last →
      Estimate (packetMap p L q A) P.start (P.finish y) (P.target y) b s)
    (hb : P.helperDen ≤ 2^B)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last)
    (l : Λ) (y x : P.Wires ι) :
    (P.targetNum R ι z l y x).natAbs ≤ 2^((a+(b+B))*card (ι × Fin 4)) :=
  wire_bits (P.target_height R ι hi hp ht hb hz) l y x

theorem helper_entry
    (hp : Estimate (packetMap p L q A) (Subtype.val ∘ P.read hi) P.start
      (P.common R) a t)
    (hh : P.AtHelper p A ℓ B s)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last)
    (hw : ∀ l j, (w l j).natAbs ≤ P.middle.first)
    (he : ∀ l j, w l j ≡ z l j [ZMOD (↑(ℓ^2 : ℕ) : ℤ)])
    (l : Λ) (y x : P.Wires ι) :
    (P.helperNum R ι ℓ z w l y x).natAbs ≤ 2^((a+B)*card (ι × Fin 4)) :=
  wire_bits (P.helper_height R ι hi hp hh hz hw he) l y x

theorem target_rows
    (hp : Estimate (packetMap p L q A) (Subtype.val ∘ P.read hi) P.start
      (P.common R) a t)
    (ht : ∀ y : ℤ, y.natAbs ≤ P.middle.last →
      Estimate (packetMap p L q A) P.start (P.finish y) (P.target y) b s)
    (hb : P.helperDen ≤ 2^B)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last)
    (l : Λ) (y : P.Wires ι) :
    ∑ x, (P.targetNum R ι z l y x).natAbs ≤ 2^((a+(b+B))*card (ι × Fin 4)) :=
  wire_sum_bits (P.target_height R ι hi hp ht hb hz) l y

theorem helper_rows
    (hp : Estimate (packetMap p L q A) (Subtype.val ∘ P.read hi) P.start
      (P.common R) a t)
    (hh : P.AtHelper p A ℓ B s)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last)
    (hw : ∀ l j, (w l j).natAbs ≤ P.middle.first)
    (he : ∀ l j, w l j ≡ z l j [ZMOD (↑(ℓ^2 : ℕ) : ℤ)])
    (l : Λ) (y : P.Wires ι) :
    ∑ x, (P.helperNum R ι ℓ z w l y x).natAbs ≤ 2^((a+B)*card (ι × Fin 4)) :=
  wire_sum_bits (P.helper_height R ι hi hp hh hz hw he) l y

end Singmaster.Transport.Pass

