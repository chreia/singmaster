module

public import Pascal.Transport.Attachment

/-!
# One transport with a uniform target and helper alphabet

The outside path enters the buffer by the same permutation at every
center. Only the middle matrices depend on the center.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Hermite

variable {α : Type*} [Fintype α] [DecidableEq α] {d H : ℕ} {t : ℚ}
  {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
  {F : Mask → U →ₗ[K] V}

theorem Estimate.copies (ι : Type*) [Fintype ι] [DecidableEq ι]
    {A B : α → Mask} {R : Layer α α d} (hc : Estimate F A B R H t) :
    Estimate F (fun i => A i.2) (fun i => B i.2) (Layer.copies ι R) H t :=
  (hc.repeated ι).relabel (Equiv.prodComm _ _) (Equiv.prodComm _ _)

structure Pass (D L q o n : ℕ) where
  outer : Route D L q o
  middle : Route D L q n
  v : ℕ
  buffer_dvd : outer.last^4 ∣ D
  top_dvd : middle.last^4 ∣ D
  small : middle.first ≤ outer.last

namespace Pass

variable {D L q o n ℓ p A W : ℕ} (P : Pass D L q o n)

abbrev buffer := bufferAt L q P.v P.outer.last
abbrev Index := P.buffer × Fin D
abbrev start := ordinary (nodes L P.v) (q/P.v) P.outer.last D P.outer.first
abbrev joint := joined (nodes L P.v) (q/P.v) P.outer.last D P.middle.first
abbrev finish (y : ℤ) (i : P.Index) := central y * P.start i

abbrev enterDen := P.outer.denom * 1
abbrev targetDen := P.enterDen * P.middle.turnDen * P.enterDen
abbrev helperDen := P.enterDen * P.middle.auxTurnDen P.v * P.enterDen

def enter : Layer P.Index P.Index P.enterDen :=
  (Layer.copies P.buffer P.outer.main).follow
    (Layer.perm (unlink (nodes L P.v) (q/P.v) P.middle.first P.buffer_dvd)).reverse

def cross (S : Layer P.Index P.Index d) : Layer P.Index P.Index (P.enterDen*d*P.enterDen) :=
  (P.enter.follow S).follow P.enter.reverse

def target (y : ℤ) : Layer P.Index P.Index P.targetDen :=
  P.cross (Layer.copies P.buffer (P.middle.turn P.top_dvd y))

def helper (ℓ : ℕ) (y y' : ℤ) : Layer P.Index P.Index P.helperDen :=
  P.cross (P.middle.auxTurn ℓ P.v P.outer.last P.top_dvd y y')

def enterRate (W : ℕ) := P.outer.rate W + attachRate P.middle.first P.outer.last

theorem denominator_dvd : P.targetDen ∣ P.helperDen :=
  mul_dvd_mul (mul_dvd_mul (dvd_refl _) (P.middle.turnDen_dvd P.v)) (dvd_refl _)

theorem enterDen_coprime (hℓ : ℓ.Prime) (ho : ∀ i, nodes L (P.outer.aperture i) < ℓ) :
    ℓ.Coprime P.enterDen :=
  (P.outer.denom_coprime hℓ ho).mul_right (Nat.coprime_one_right _)

theorem targetDen_coprime (hℓ : ℓ.Prime) (ho : ∀ i, nodes L (P.outer.aperture i) < ℓ)
    (hm : ∀ i, nodes L (P.middle.aperture i) < ℓ) : ℓ.Coprime P.targetDen :=
  ((P.enterDen_coprime hℓ ho).mul_right (P.middle.turnDen_coprime hℓ hm)).mul_right
    (P.enterDen_coprime hℓ ho)

theorem helperDen_coprime (hℓ : ℓ.Prime) (ho : ∀ i, nodes L (P.outer.aperture i) < ℓ)
    (hm : ∀ i, nodes L (P.middle.aperture i) < ℓ) (hv : nodes L P.v < ℓ) :
    ℓ.Coprime P.helperDen :=
  ((P.enterDen_coprime hℓ ho).mul_right (P.middle.auxTurnDen_coprime hℓ hm hv)).mul_right
    (P.enterDen_coprime hℓ ho)

theorem index_card :
    Fintype.card P.Index = nodes L P.v * (q/P.v) * P.outer.last^4 * D := by
  rw [Fintype.card_prod, card_alphabet, Fintype.card_fin D]

variable [Fact p.Prime]

theorem estimate_enter (hu : ∀ i, PacketScale L q A W p (P.outer.aperture i))
    {b : Fin o → ℕ} (hb : ∀ i, 2+nodes L (P.outer.aperture i)+P.outer.radius i.succ ≤ 2^(b i))
    (c : Mask) :
    Estimate (packetMap p L q A) (fun i => c * P.start i) (fun i => c * P.joint i)
      P.enter (P.outer.bits b) (P.enterRate W) := by
  have he := (P.outer.translated hu hb c).copies P.buffer
  have hh := estimate_unlink (packetMap p L q A) (nodes L P.v) (q/P.v)
    P.outer.pos P.buffer_dvd P.small c
  exact he.follow hh.reverse

theorem estimate_cross (hu : ∀ i, PacketScale L q A W p (P.outer.aperture i))
    {b : Fin o → ℕ} (hb : ∀ i, 2+nodes L (P.outer.aperture i)+P.outer.radius i.succ ≤ 2^(b i))
    {S : Layer P.Index P.Index d} {y : ℤ}
    (hs : Estimate (packetMap p L q A) P.joint
      (buffered (nodes L P.v) (q/P.v) P.outer.last (shifted D P.middle.first y)) S H t) :
    Estimate (packetMap p L q A) P.start (P.finish y) (P.cross S)
      (2 * P.outer.bits b + H) (2 * P.enterRate W + t) := by
  have hi := P.estimate_enter hu hb 1
  simp only [one_mul] at hi
  rw [buffered_shifted] at hs
  have he := P.estimate_enter hu hb (central y)
  apply ((hi.follow hs).follow he.reverse).mono
  · omega
  · exact le_of_eq (by ring)

def targetBits (b : Fin o → ℕ) (c : Fin n → ℕ) :=
  2 * P.outer.bits b + 2 * P.middle.bits c

def targetRate (W : ℕ) :=
  2 * P.enterRate W + (2 * P.middle.rate W + centerRate P.middle.last)

def helperBits (b : Fin o → ℕ) (c : Fin n → ℕ) (B : ℕ) :=
  2 * P.outer.bits b + P.middle.auxTurnBits c P.v B

def helperRate (W : ℕ) :=
  2 * P.enterRate W + P.middle.auxTurnRate W P.v

theorem estimate_target (ho : ∀ i, PacketScale L q A W p (P.outer.aperture i))
    {b : Fin o → ℕ} (hb : ∀ i, 2+nodes L (P.outer.aperture i)+P.outer.radius i.succ ≤ 2^(b i))
    (hm : ∀ i, PacketScale L q A W p (P.middle.aperture i))
    {c : Fin n → ℕ} (hc : ∀ i, 2+nodes L (P.middle.aperture i)+P.middle.radius i.succ ≤ 2^(c i))
    {y : ℤ} (hy : y.natAbs ≤ P.middle.last) :
    Estimate (packetMap p L q A) P.start (P.finish y) (P.target y)
      (P.targetBits b c) (P.targetRate W) :=
  P.estimate_cross ho hb (P.middle.turn_buffered hm hc P.top_dvd hy P.v P.outer.last)

theorem estimate_helper (ho : ∀ i, PacketScale L q A W p (P.outer.aperture i))
    {b : Fin o → ℕ} (hb : ∀ i, 2+nodes L (P.outer.aperture i)+P.outer.radius i.succ ≤ 2^(b i))
    (hm : ∀ i, PacketScale L q A W p (P.middle.aperture i))
    (hv : PacketScale L q A W p P.v) {a B : ℕ}
    (hr : Room P.v (nodes L P.v) P.outer.last ℓ a)
    (hℓ : 0 < ℓ) (ha : ∀ i, 2*ℓ^2+nodes L (P.middle.aperture i) ≤ a)
    {c : Fin n → ℕ} (hc : ∀ i, 2+nodes L (P.middle.aperture i)+ℓ^2 ≤ 2^(c i))
    (hB : 2+nodes L P.v+Word.repairRadius ℓ a ≤ 2^B)
    (ha' : ℓ^2 ≤ a) (hs : 2*P.middle.first ≤ a)
    {y y' : ℤ} (hy : y.natAbs ≤ P.middle.last) (hy' : y'.natAbs ≤ P.middle.first)
    (he : y' ≡ y [ZMOD (↑(ℓ^2 : ℕ) : ℤ)]) :
    Layer.Compatible ℓ (P.target y) (P.helper ℓ y y') ∧
    Estimate (packetMap p L q A) P.start (P.finish y') (P.helper ℓ y y')
      (P.helperBits b c B) (P.helperRate W) := by
  have h := P.middle.simulate_turn hm hv hr hℓ ha hc hB P.top_dvd ha' hs hy hy' he
  have h₀ := Layer.Compatible.refl ℓ P.enter
  exact ⟨(h₀.follow h.1).follow h₀.reverse, P.estimate_cross ho hb h.2⟩

end Pass
end Singmaster.Transport
