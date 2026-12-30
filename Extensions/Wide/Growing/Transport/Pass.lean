module

public import Pascal.Packet.Pass

/-!
# Integer transport with a separate shift on each channel
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport.Pass

open Singmaster.Packet Fintype

variable {D L q o n c ℓ : ℕ} {Λ : Type*}
    (P : Pass D L q o n) (R : Route D L q c) (ι : Type*)

def plainLayersWide (z : Λ → ι × Fin 4 → ℤ) (l : Λ) (j : ι × Fin 4) :
    Layer P.Index P.Index P.targetDen := P.target (z l j)

def individualHelpersWide (ℓ : ℕ) (z w : Λ → ι × Fin 4 → ℤ) (l : Λ) (j : ι × Fin 4) :
    Layer P.Index P.Index P.helperDen := P.helper ℓ (z l j) (w l j)

/-- The target is padded once for all helper primes. -/
def targetLayersWide (z : Λ → ι × Fin 4 → ℤ) :
    Λ → ι × Fin 4 → Layer P.Index P.Index (P.transferDen R) :=
  pathLayer (fun _ => P.common R)
    (enlarge (P.plainLayersWide ι z) P.denominator_dvd P.helperDen_pos)

def helperLayersWide (ℓ : ℕ) (z w : Λ → ι × Fin 4 → ℤ) :
    Λ → ι × Fin 4 → Layer P.Index P.Index (P.transferDen R) :=
  pathLayer (fun _ => P.common R) (P.individualHelpersWide ι ℓ z w)

/-- The arrays supplied to the target and helper packet banks. -/
def targetMatricesWide (z : Λ → ι × Fin 4 → ℤ) :
    Λ → ι × Fin 4 → Matrix P.Index P.Index ℤ := channelNum (P.targetLayersWide R ι z)

def helperMatricesWide (ℓ : ℕ) (z w : Λ → ι × Fin 4 → ℤ) :
    Λ → ι × Fin 4 → Matrix P.Index P.Index ℤ := channelNum (P.helperLayersWide R ι ℓ z w)

variable [Fintype ι]

def targetNumWide (z : Λ → ι × Fin 4 → ℤ) : Λ → P.Wires ι → P.Wires ι → ℤ :=
  wireNum (P.targetMatricesWide R ι z)

def helperNumWide (ℓ : ℕ) (z w : Λ → ι × Fin 4 → ℤ) : Λ → P.Wires ι → P.Wires ι → ℤ :=
  wireNum (P.helperMatricesWide R ι ℓ z w)

theorem congruentWide {z w : Λ → ι × Fin 4 → ℤ}
    (hc : ℓ.Coprime P.targetDen)
    (h : ∀ l j, Layer.Compatible ℓ (P.target (z l j)) (P.helper ℓ (z l j) (w l j)))
    (l : Λ) (y x : P.Wires ι) :
    P.helperNumWide R ι ℓ z w l y x ≡ P.targetNumWide R ι z l y x [ZMOD (ℓ : ℤ)] :=
  pathLayer_modEq (T := P.plainLayersWide ι z) (H := P.individualHelpersWide ι ℓ z w)
    (fun _ => P.common R) P.denominator_dvd P.helperDen_pos hc
    h l y x

variable [DecidableEq ι] {K : Type*} [Field K]

theorem target_leftWide (z : Λ → ι × Fin 4 → ℤ) (hd : (P.transferDen R : K) ≠ 0)
    (l : Λ) (x' x : P.Wires ι) :
    ∑ y, wireInv K (P.targetLayersWide R ι z) l x' y * (P.targetNumWide R ι z l y x : K) =
      if x' = x then 1 else 0 := wire_left _ hd l x' x

theorem helper_leftWide (ℓ : ℕ) (z w : Λ → ι × Fin 4 → ℤ) (hd : (P.transferDen R : K) ≠ 0)
    (l : Λ) (x' x : P.Wires ι) :
    ∑ y, wireInv K (P.helperLayersWide R ι ℓ z w) l x' y * (P.helperNumWide R ι ℓ z w l y x : K) =
      if x' = x then 1 else 0 := wire_left _ hd l x' x

end Singmaster.Transport.Pass
