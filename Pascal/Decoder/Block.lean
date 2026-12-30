module

public import Pascal.Decoder.Approximation

/-!
# One normalized block

The same multiplier normalizes the two representatives. At the selected
center both become 1. At every center satisfying the graph equation the
two agree in any jet algebra with the indicated cutoffs.
-/

@[expose] public section

namespace Singmaster.Decoder.Frame

open Majority Contact Graph Pair MvPolynomial
open Products (scale4)

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable {m n L c D U J t : ℕ} (F : Frame K R m n L)
variable [Fact F.c.p.Prime] [CharP K F.c.p]

/-- A product jet evaluation on a good block kills the diagonal errors
and all terms of Witt degree greater than Jp in the translated coordinates. -/
structure At (J : ℕ) (x : Fin 4 → W F.c.p K) (φ : R →+* S) : Prop where
  diag : ∀ g ∈ F.c.I ^ (2 * J + 1), φ g = 0
  witt : ∀ g, wShift x g ∈ orderIdeal K (incrementWeight F.c.p) (J * F.c.p + 1) → φ (F.w g) = 0

/-- The two representatives and the high quotient satisfy simultaneous
degree and interpolation bounds. -/
structure Block (t J c d : ℕ) (a : Fin 4 → W F.c.p K) (A B H : R) : Prop where
  div : B = F.c.q ^ (d * t - 2 * J) * H
  ordA : F.c.ord.bound (lowCost t J c d * scale4 m n L) A
  ordB : F.c.ord.bound (c * t * scale4 m n L) B
  ordH : F.c.ord.bound (c * t * scale4 m n L) H
  witA : F.c.wit.bound (c * t * F.c.p) A
  witB : F.c.wit.bound (c * t * F.c.p) B
  witH : F.c.wit.bound (c * t * F.c.p) H
  agree : ∀ {S : Type} [CommRing S] (x : Fin 4 → W F.c.p K) (φ : R →+* S),
    Centered m n x → F.At J x φ → φ A = φ B
  unit : ∀ {S : Type} [CommRing S] (φ : R →+* S), F.At J a φ → φ B = 1

variable {F} {x : Fin 4 → W F.c.p K} {φ : R →+* S} {A B : R} {g h : Jet K}

theorem At.replace (v : F.At J x φ) (hd : F.w g - A ∈ F.c.I ^ (2 * J + 1)) :
    φ A = φ (F.w g) := by
  have hv := v.diag _ hd
  rw [map_sub, sub_eq_zero] at hv
  exact hv.symm

theorem At.equal (v : F.At J x φ)
    (hd : wShift x g - wShift x h ∈ orderIdeal K (incrementWeight F.c.p) (J * F.c.p + 1)) :
    φ (F.w g) = φ (F.w h) := by
  have hv := v.witt (g - h) (by rwa [map_sub])
  rwa [map_sub, map_sub, sub_eq_zero] at hv

theorem At.unit (v : F.At J x φ)
    (hd : wShift x g - 1 ∈ orderIdeal K (incrementWeight F.c.p) (J * F.c.p + 1)) :
    φ (F.w g) = 1 := by
  have hv := v.witt (g - 1) (by rwa [map_sub, map_one])
  rwa [map_sub, map_sub, map_one, map_one, sub_eq_zero] at hv

variable (F)

/-- Simultaneous low and high decoding for one block, normalized at a. -/
theorem normalized (hm : 0 < m) (hn : 0 < n) {f g : Jet K}
    (h : Paired F.c.p m n D U f g) (s : Slack t J D U c L)
    {a : Fin 4 → W F.c.p K} (ha : Centered m n a) (hne : wEval a f ≠ 0) :
    ∃ A B H : R, F.Block t J c (D + 382) a A B H := by
  have hne' : wEval a (g ^ t) ≠ 0 := by
    rw [map_pow, ← wEval_pair h ha]
    exact pow_ne_zero _ hne
  obtain ⟨r, hr, hr'⟩ := wShift_inverse_jet a hne' (J * F.c.p)
  have h₁ := F.w_weight hr
  obtain ⟨A, H, he, he', ho, ho', ho'', hw, hw', hw''⟩ := F.approximate hm hn h s
  let B := F.c.q ^ ((D + 382) * t - 2 * J) * H
  refine ⟨F.w r * A, F.w r * B, F.w r * H, ?_⟩
  refine ⟨mul_left_comm _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using F.c.ord.times h₁.1 ho
  · simpa using F.c.ord.times h₁.1 ho'
  · simpa using F.c.ord.times h₁.1 ho''
  · exact F.c.wit.mono (F.c.wit.times h₁.2 hw) (s.witt _)
  · exact F.c.wit.mono (F.c.wit.times h₁.2 hw') (s.witt _)
  · exact F.c.wit.mono (F.c.wit.times h₁.2 hw'') (s.witt _)
  · intro T _ x φ hx v
    rw [map_mul, map_mul, v.replace he, v.replace he', v.equal (wShift_amplify h hx t J)]
  · intro T _ φ v
    rw [map_mul, v.replace he', ← map_mul, ← map_mul]
    exact v.unit hr'

end Singmaster.Decoder.Frame
