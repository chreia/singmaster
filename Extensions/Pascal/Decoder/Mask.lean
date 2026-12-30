module

public import Pascal.Decoder.Bank
public import Pascal.Packet.Bank

/-!
# Decoding at integer masks

Reduction of the central offset in an output mask supplies the center
of the Witt jet on the corresponding channel.
-/

@[expose] public section

namespace Singmaster.Decoder

open Packet (packetBank packetBank_F packetBank_G packetBank_range reduceMask)
open Transport (Mask)
open Cuts (attach column)

variable {K ι X Y : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
variable {p J d A N k m n e : ℕ} [Fact p.Prime] [CharP K p]
variable {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
variable {g : Products.Grid X Y K} {a : Lift p m n g}
variable {V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Pool ι K}

variable {Λ I O R S : Type}
variable (input : I → R) (output : O → S)
variable (source : R → Mask) (target : Λ → Channel ι → S → Mask)
variable (Z : Λ → Channel ι → Matrix O I ℤ) (c : Λ → Channel ι → K)
variable (h : ∀ i, Decodes k J m n e d a i (V i))
variable (hd : A + d ≤ N) (hA : 4 * A ≤ J * p)
variable (l : Λ) (x : Channel ι → I) (i : Output ι p A) (y : Channel ι → O)
variable (ν : Channel ι → Mask)

local notation "T" => packetBank p N A K input output source target Z c
local notation "Φ" => linear A N (post (g.S₁ J r₁ r₂) V) (reduceMask p K ∘ ν)

include h hd hA

theorem mask_target (b : X × Y) (u : Products.Jet J) (P : MvPolynomial (Fin 4) K)
    (z : Channel ι → ℤ)
    (hz : ∀ j, (z j : Graph.W p K) = a.point b j.2)
    (ht : ∀ j, target l j (output (y j)) = Mask.central (z j) * ν j) :
    let w := column (g.point b) (fun s => P * lower r₁ r₂ s) u.1
    (Φ) (attach _ w ((T).source l x i y)) -
      (∏ j, (T).transport l j (y j) (x j)) • attach _ w (Pi.single i 1) =
    (Φ) (attach _ w ((T).error k l x i y)) := by
  have hN := (Nat.le_add_right _ _).trans hd
  refine bank_target (T) h hd hA
    (packetBank_F p N A K input output source target Z c hN) l x i y
    (packetBank_G p N A K input output source target Z c hN l) _ b u P ?_
  intro j
  have hr := packetBank_range p N A K input output source target Z c l j (output (y j))
  rw [ht, map_mul, Packet.reduce_central, hz] at hr
  exact hr

theorem mask_helper {X' Y' : Type} {G : Products.Grid X' Y' K} (a' : Lift p m n G)
    (b : X' × Y') (u : Products.Jet J) (P : MvPolynomial (Fin 4) K)
    (z : Channel ι → ℤ)
    (hz : ∀ j, (z j : Graph.W p K) = a'.point b j.2)
    (ht : ∀ j, target l j (output (y j)) = Mask.central (z j) * ν j) :
    let w := column (G.point b)
      (fun s => P * (lower r₁ r₂ - upper m e r₁ r₂ : RowIndex r₁ r₂ → MvPolynomial (Fin 4) K) s)
      u.1
    (Φ) (attach _ w ((T).source l x i y)) = (Φ) (attach _ w ((T).error k l x i y)) := by
  have hN := (Nat.le_add_right _ _).trans hd
  refine bank_helper (T) h hd hA
    (packetBank_F p N A K input output source target Z c hN) l x i y
    (packetBank_G p N A K input output source target Z c hN l) _ a' b u P ?_
  intro j
  have hr := packetBank_range p N A K input output source target Z c l j (output (y j))
  rw [ht, map_mul, Packet.reduce_central, hz] at hr
  exact hr

omit h hd hA [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem centerLift_cast {t : ℕ} (f : X → Products.Center t m) (g : Y → Products.Center t n)
    (b : X × Y) (j : Fin 4) :
    ((Products.Center.grid ℤ f g).point b j : Graph.W p K) = (centerLift K p f g).point b j :=
  Products.Center.map_grid f g (Int.castRingHom (Graph.W p K)) b j

end Singmaster.Decoder
