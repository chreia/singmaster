module

public import Pascal.Transport.Central

/-!
# Expansion, central matching and inverse expansion
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Hermite

variable {D L q n v w ℓ W A p a B m : ℕ} {y y' : ℤ}


theorem small_replacement (h : y' ≡ y [ZMOD (↑(ℓ^2 : ℕ) : ℤ)])
    (hy : y'.natAbs ≤ m) (ha : 2*m ≤ a) :
    Replacement ℓ a (shifted D m y') (shifted D m y) := by
  have hb : Bounded m (central y') := by
    have hz : m ≤ m*m := by nlinarith
    exact ⟨Nat.zero_le _, Nat.zero_le _, hy.trans hz⟩
  refine ⟨fun i => ?_, fun i => (Congruent.central h).mul (.refl _ _)⟩
  exact (hb.mul (canonical_bounded D m i)).mono (by omega)

namespace Route

variable (R : Route D L q n)

abbrev turnDen := R.denom * 1 * R.denom
abbrev auxTurnDen (v : ℕ) := R.auxDen v * denAt L q v ^ 6 * R.auxDen v

def turn (h : R.last^4 ∣ D) (y : ℤ) : Layer (Fin D) (Fin D) R.turnDen :=
  (R.main.follow (Layer.perm (topMatch h y))).follow R.main.reverse

def branch (ℓ : ℕ) (y y' : ℤ) (i : Fin (n+1)) (j : Fin D) : Mask :=
  if i = 0 then shifted D R.first y' j else reduce (ℓ^2) (shifted D (R.radius i) y j)

def auxTurn (ℓ v w : ℕ) (h : R.last^4 ∣ D) (y y' : ℤ) :
    Layer (bufferAt L q v w × Fin D) (bufferAt L q v w × Fin D) (R.auxTurnDen v) :=
  let X := R.branch ℓ 0 0
  let Y := R.branch ℓ y y'
  let T := repairTop L q v w ℓ h y (X (Fin.last n)) (Y (Fin.last n))
  ((R.helper ℓ v w (central 0) X).follow T).follow (R.helper ℓ v w (central y) Y).reverse

theorem branch_zero (ℓ : ℕ) (y y' : ℤ) : R.branch ℓ y y' 0 = shifted D R.first y' := by
  funext i
  simp [branch]

theorem branch_replacement (hℓ : 0 < ℓ) (ha : ℓ^2 ≤ a)
    (hs : 2*R.first ≤ a) (hy : y'.natAbs ≤ R.first)
    (hc : y' ≡ y [ZMOD (↑(ℓ^2 : ℕ) : ℤ)]) (i : Fin (n+1)) :
    Replacement ℓ a (R.branch ℓ y y' i) (fun j => central y * R.listAt i j) := by
  by_cases hi : i = 0
  · subst i
    rw [branch_zero]
    exact small_replacement hc hy hs
  · unfold branch
    simp only [ite_eq_right hi]
    exact Replacement.canonical hℓ ha (shifted D (R.radius i) y)

theorem turnDen_dvd (v : ℕ) : R.turnDen ∣ R.auxTurnDen v :=
  mul_dvd_mul (mul_dvd_mul (R.denom_dvd v) (one_dvd _)) (R.denom_dvd v)

theorem turnDen_coprime (hℓ : ℓ.Prime) (hu : ∀ i, nodes L (R.aperture i) < ℓ) :
    ℓ.Coprime R.turnDen :=
  ((R.denom_coprime hℓ hu).mul_right (Nat.coprime_one_right _)).mul_right
    (R.denom_coprime hℓ hu)

theorem auxTurnDen_coprime (hℓ : ℓ.Prime) (hu : ∀ i, nodes L (R.aperture i) < ℓ)
    (hv : nodes L v < ℓ) : ℓ.Coprime (R.auxTurnDen v) :=
  ((R.auxDen_coprime hℓ hu hv).mul_right
    ((denAt_coprime q hℓ hv).pow_right _)).mul_right (R.auxDen_coprime hℓ hu hv)

variable [Fact p.Prime]

theorem estimate_turn (hu : ∀ i, PacketScale L q A W p (R.aperture i))
    {b : Fin n → ℕ} (hb : ∀ i, 2+nodes L (R.aperture i)+R.radius i.succ ≤ 2^(b i))
    (h : R.last^4 ∣ D) (hy : y.natAbs ≤ R.last) (g : Mask) :
    Estimate (fun x => packetMap p L q A (g*x)) (canonical D R.first) (shifted D R.first y)
      (R.turn h y) (2 * R.bits b) (2 * R.rate W + centerRate R.last) := by
  have hs := R.estimate hu hb g
  have ht := estimate_top (fun x => packetMap p L q A (g*x)) R.pos h hy
  have hf := R.estimate hu hb (g*central y)
  have hi : Estimate (fun x => packetMap p L q A (g*x))
      (shifted D R.first y) (shifted D R.last y) R.main (R.bits b) (R.rate W) := by
    apply Estimate.translate (central y)
    simpa only [mul_assoc] using! hf
  apply ((hs.follow ht).follow hi.reverse).mono
  · omega
  · exact le_of_eq (by ring)

theorem turn_buffered (hu : ∀ i, PacketScale L q A W p (R.aperture i))
    {b : Fin n → ℕ} (hb : ∀ i, 2+nodes L (R.aperture i)+R.radius i.succ ≤ 2^(b i))
    (h : R.last^4 ∣ D) (hy : y.natAbs ≤ R.last) (v w : ℕ) :
    Estimate (packetMap p L q A)
      (buffered (nodes L v) (q/v) w (canonical D R.first))
      (buffered (nodes L v) (q/v) w (shifted D R.first y))
      (Layer.copies (bufferAt L q v w) (R.turn h y))
      (2 * R.bits b) (2 * R.rate W + centerRate R.last) :=
  Estimate.copies_left (R.estimate_turn hu hb h hy) _ _ _

def auxTurnBits (b : Fin n → ℕ) (v B : ℕ) :=
  2 * R.bits b + (44*n+1) * repairBits (nodes L v) (q/v) B

def auxTurnRate (W v : ℕ) :=
  2 * R.rate W + centerRate R.last + (44*(n:ℚ)+1) * repairRate (lossConst L W) v

theorem simulate_turn (hu : ∀ i, PacketScale L q A W p (R.aperture i))
    (hv : PacketScale L q A W p v) (hr : Room v (nodes L v) w ℓ a)
    (hℓ : 0 < ℓ) (ha : ∀ i, 2*ℓ^2+nodes L (R.aperture i) ≤ a)
    {b : Fin n → ℕ} (hb : ∀ i, 2+nodes L (R.aperture i)+ℓ^2 ≤ 2^(b i))
    (hB : 2+nodes L v+Word.repairRadius ℓ a ≤ 2^B) (h : R.last^4 ∣ D)
    (ha' : ℓ^2 ≤ a) (hs : 2*R.first ≤ a) (hy : y.natAbs ≤ R.last)
    (hy' : y'.natAbs ≤ R.first) (hc : y' ≡ y [ZMOD (↑(ℓ^2 : ℕ) : ℤ)]) :
    Layer.Compatible ℓ (Layer.copies (bufferAt L q v w) (R.turn h y))
      (R.auxTurn ℓ v w h y y') ∧
    Estimate (packetMap p L q A)
      (buffered (nodes L v) (q/v) w (canonical D R.first))
      (buffered (nodes L v) (q/v) w (shifted D R.first y'))
      (R.auxTurn ℓ v w h y y') (R.auxTurnBits b v B) (R.auxTurnRate W v) := by
  have hx := R.branch_replacement (y := 0) (y' := 0) hℓ ha' hs (by simp) .rfl
  have hz := R.branch_replacement hℓ ha' hs hy' hc
  have hx' : Replacement ℓ a (R.branch ℓ 0 0 (Fin.last n)) (canonical D R.last) := by
    simpa only [central_zero, one_mul] using! hx (Fin.last n)
  have h₁ := R.simulate hu hv hr hℓ ha hb hB (central 0) hx
  have h₂ := simulate_top R.pos h hy hv hr hB hx' (hz (Fin.last n))
  have h₃ := R.simulate hu hv hr hℓ ha hb hB (central y) hz
  constructor
  · rw [turn, Layer.copies_follow, Layer.copies_follow, Layer.copies_reverse]
    exact (h₁.1.follow h₂.1).follow h₃.1.reverse
  · have hh := (h₁.2.follow h₂.2).follow h₃.2.reverse
    rw [branch_zero, branch_zero, show shifted D R.first 0 = canonical D R.first by
      funext i; simp [shifted]] at hh
    apply hh.mono
    · exact le_of_eq (by unfold auxTurnBits; ring)
    · exact le_of_eq (by unfold auxTurnRate; ring)

end Route
end Singmaster.Transport
