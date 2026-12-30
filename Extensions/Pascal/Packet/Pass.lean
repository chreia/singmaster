module

public import Pascal.Packet.Rates
public import Pascal.Transport.Endpoints

/-!
# Integer transport matrices for the two-slot pass

The target and helper matrices have exactly the same denominator.
The chosen integers depend on the routes, shifts and helper modulus.
All statements about field reductions use these same integers.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport.Pass

open Singmaster.Packet Fintype

variable {D L q o n c ℓ : ℕ} {Λ : Type*}
    (P : Pass D L q o n) (R : Route D L q c) (ι : Type*)

abbrev transferDen := R.denom * P.helperDen

theorem helperDen_pos : 0 < P.helperDen := (P.helper 0 0 0).positive

theorem transferDen_pos : 0 < P.transferDen R :=
  Nat.mul_pos R.main.positive P.helperDen_pos

def plainLayers (z : Λ → Fin 4 → ℤ) (l : Λ) (j : ι × Fin 4) :
    Layer P.Index P.Index P.targetDen := P.target (z l j.2)

def individualHelpers (ℓ : ℕ) (z w : Λ → Fin 4 → ℤ) (l : Λ) (j : ι × Fin 4) :
    Layer P.Index P.Index P.helperDen := P.helper ℓ (z l j.2) (w l j.2)

/-- The target is padded once for all helper primes. -/
def targetLayers (z : Λ → Fin 4 → ℤ) :
    Λ → ι × Fin 4 → Layer P.Index P.Index (P.transferDen R) :=
  pathLayer (fun _ => P.common R)
    (enlarge (P.plainLayers ι z) P.denominator_dvd P.helperDen_pos)

def helperLayers (ℓ : ℕ) (z w : Λ → Fin 4 → ℤ) :
    Λ → ι × Fin 4 → Layer P.Index P.Index (P.transferDen R) :=
  pathLayer (fun _ => P.common R) (P.individualHelpers ι ℓ z w)

/-- The arrays supplied to the target and helper packet banks. -/
def targetMatrices (z : Λ → Fin 4 → ℤ) :
    Λ → ι × Fin 4 → Matrix P.Index P.Index ℤ := channelNum (P.targetLayers R ι z)

def helperMatrices (ℓ : ℕ) (z w : Λ → Fin 4 → ℤ) :
    Λ → ι × Fin 4 → Matrix P.Index P.Index ℤ := channelNum (P.helperLayers R ι ℓ z w)

variable [Fintype ι]

abbrev Wires := ι × Fin 4 → P.Index

def targetNum (z : Λ → Fin 4 → ℤ) : Λ → P.Wires ι → P.Wires ι → ℤ :=
  wireNum (P.targetMatrices R ι z)

def helperNum (ℓ : ℕ) (z w : Λ → Fin 4 → ℤ) : Λ → P.Wires ι → P.Wires ι → ℤ :=
  wireNum (P.helperMatrices R ι ℓ z w)

theorem congruent {z w : Λ → Fin 4 → ℤ}
    (hc : ℓ.Coprime P.targetDen)
    (h : ∀ l j, Layer.Compatible ℓ (P.target (z l j)) (P.helper ℓ (z l j) (w l j)))
    (l : Λ) (y x : P.Wires ι) :
    P.helperNum R ι ℓ z w l y x ≡ P.targetNum R ι z l y x [ZMOD (ℓ : ℤ)] :=
  pathLayer_modEq (T := P.plainLayers ι z) (H := P.individualHelpers ι ℓ z w)
    (fun _ => P.common R) P.denominator_dvd P.helperDen_pos hc
    (fun j i => h j i.2) l y x

variable [DecidableEq ι] {K : Type*} [Field K]

theorem target_left (z : Λ → Fin 4 → ℤ) (hd : (P.transferDen R : K) ≠ 0)
    (l : Λ) (x' x : P.Wires ι) :
    ∑ y, wireInv K (P.targetLayers R ι z) l x' y * (P.targetNum R ι z l y x : K) =
      if x' = x then 1 else 0 := wire_left _ hd l x' x

theorem helper_left (ℓ : ℕ) (z w : Λ → Fin 4 → ℤ) (hd : (P.transferDen R : K) ≠ 0)
    (l : Λ) (x' x : P.Wires ι) :
    ∑ y, wireInv K (P.helperLayers R ι ℓ z w) l x' y * (P.helperNum R ι ℓ z w l y x : K) =
      if x' = x then 1 else 0 := wire_left _ hd l x' x

theorem transferDen_rat : (P.transferDen R : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (P.transferDen_pos R).ne'

theorem transferDen_prime {p : ℕ} [CharP K p] (hp : P.transferDen R < p) :
    (P.transferDen R : K) ≠ 0 :=
  fun he => Nat.not_dvd_of_pos_of_lt (P.transferDen_pos R) hp
    ((CharP.cast_eq_zero_iff K p _).mp he)

end Singmaster.Transport.Pass

