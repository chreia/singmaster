module

public import Pascal.Packet.Pass

/-!
# Packet banks on the two endpoints of a pass

These banks have the same index type at both ends. The target bank
and every helper bank use the same input and output symbol readers.
Only the central shifts and their integral matrices differ.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Transport.Pass

open Singmaster.Packet Fintype

variable {D L q o n c p A ℓ a b B : ℕ} {Λ : Type*} {s t : ℚ}
    (P : Pass D L q o n) (R : Route D L q c) (ι : Type*)
    (hi : R.first^4 ∣ D) (hf : P.outer.first^4 ∣ D)

/-- Every block uses the same four center coordinates. -/
def centers (z : Λ → Fin 4 → ℤ) (l : Λ) (j : ι × Fin 4) : Symbol P.outer.first → Mask :=
  centralList P.outer.first (z l j.2)

def targetBank (p A : ℕ) [Fact p.Prime] (z : Λ → Fin 4 → ℤ) :=
  packetBank p (L*q*p) (A*p) (ZMod p) (P.read hi) (P.read hf)
    Subtype.val (P.centers ι z) (P.targetMatrices R ι z) (fun _ _ => 1)

def helperBank (p A ℓ : ℕ) [Fact p.Prime] (z w : Λ → Fin 4 → ℤ) :=
  packetBank p (L*q*p) (A*p) (ZMod p) (P.read hi) (P.read hf)
    Subtype.val (P.centers ι w) (P.helperMatrices R ι ℓ z w) (fun _ _ => 1)

variable [Fact p.Prime]

theorem target_transport [Fintype ι] (z : Λ → Fin 4 → ℤ)
    (l : Λ) (y x : P.Wires ι) :
    (∏ j, (P.targetBank R ι hi hf p A z).transport l j (y j) (x j)) =
      (P.targetNum R ι z l y x : ZMod p) :=
  wire_bank _ _ _ _ _ _ _ l y x

theorem helper_transport [Fintype ι] (z w : Λ → Fin 4 → ℤ)
    (l : Λ) (y x : P.Wires ι) :
    (∏ j, (P.helperBank R ι hi hf p A ℓ z w).transport l j (y j) (x j)) =
      (P.helperNum R ι ℓ z w l y x : ZMod p) :=
  wire_bank _ _ _ _ _ _ _ l y x

/-- A common bound on the individual helper matrices, including the
zero shift, bounds the factor used when padding the target. -/
theorem helperDen_bound
    (hh : Estimate (packetMap p L q A) P.start (P.finish 0) (P.helper ℓ 0 0) B s) :
    P.helperDen ≤ 2^B := hh.floor.height.1

theorem target_repair {z : Λ → Fin 4 → ℤ}
    (hp : Estimate (packetMap p L q A) (Subtype.val ∘ P.read hi) P.start
      (P.common R) a t)
    (ht : ∀ y : ℤ, y.natAbs ≤ P.middle.last →
      Estimate (packetMap p L q A) P.start (P.finish y) (P.target y) b s)
    (hb : P.helperDen ≤ 2^B)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last) :
    Nonempty ((P.targetBank R ι hi hf p A z).Repair
      (allowance p (L*q*p) (A*p) (card P.Index) t)
      (allowance p (L*q*p) (A*p) (card P.Index) s)) := by
  refine enlarged_repair (p := p) (A := A*p) (N := L*q*p) (K := ZMod p)
    (P := fun _ => P.common R) (T := P.plainLayers ι z) (P.read hi) (P.read hf)
    Subtype.val (P.centers ι z) (fun _ => P.start) (h := a) (t := t) (b := b) (s := s)
    (fun _ => hp) ?_ P.denominator_dvd P.helperDen_pos hb
  intro l j
  have he := ht _ (hz l j.2)
  rw [P.finish_eq hf] at he
  exact he

/-- A scalar transport estimate for every pair of compatible shifts. -/
abbrev AtHelper (p A ℓ B : ℕ) [Fact p.Prime] (s : ℚ) : Prop :=
  ∀ y y' : ℤ, y.natAbs ≤ P.middle.last → y'.natAbs ≤ P.middle.first →
    y' ≡ y [ZMOD (↑(ℓ^2 : ℕ) : ℤ)] →
    Layer.Compatible ℓ (P.target y) (P.helper ℓ y y') ∧
    Estimate (packetMap p L q A) P.start (P.finish y') (P.helper ℓ y y') B s

theorem denominator_bound (hh : P.AtHelper p A ℓ B s) : P.helperDen ≤ 2^B :=
  P.helperDen_bound (hh 0 0 (by simp) (by simp) .rfl).2

theorem helper_repair {z w : Λ → Fin 4 → ℤ}
    (hp : Estimate (packetMap p L q A) (Subtype.val ∘ P.read hi) P.start
      (P.common R) a t)
    (hh : P.AtHelper p A ℓ B s)
    (hz : ∀ l j, (z l j).natAbs ≤ P.middle.last)
    (hw : ∀ l j, (w l j).natAbs ≤ P.middle.first)
    (he : ∀ l j, w l j ≡ z l j [ZMOD (↑(ℓ^2 : ℕ) : ℤ)]) :
    Nonempty ((P.helperBank R ι hi hf p A ℓ z w).Repair
      (allowance p (L*q*p) (A*p) (card P.Index) t)
      (allowance p (L*q*p) (A*p) (card P.Index) s)) := by
  refine pathLayer_repair (p := p) (A := A*p) (N := L*q*p) (K := ZMod p)
    (P := fun _ => P.common R) (T := P.individualHelpers ι ℓ z w) (P.read hi) (P.read hf)
    Subtype.val (P.centers ι w) (fun _ => P.start) (h := a) (t := t) (b := B) (s := s)
    (fun _ => hp) ?_
  intro l j
  have hi' := (hh _ _ (hz l j.2) (hw l j.2) (he l j.2)).2
  rw [P.finish_eq hf] at hi'
  exact hi'

end Singmaster.Transport.Pass

