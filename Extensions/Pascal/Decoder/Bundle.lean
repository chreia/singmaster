module

public import Pascal.Decoder.Rectangle

/-!
# Simultaneous target and helper identities

The same map works for the target rectangle and every helper
rectangle. All transport matrices and scalar normalizations may be
specified after choosing the map.
-/

@[expose] public section

namespace Singmaster.Decoder

open Rectangle (Tag Label interpolation primary difference actual ideal)
open Products (Probe targetGrid helperGrid)
open Packet (packetBank)
open Transport (Mask)

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {p A N g n₁ m₁ n₂ m₂ r s : ℕ} [Fact p.Prime] [CharP K p]
variable (h : Left g n₁ m₁) (H : Left g n₂ m₂) (hr : r ≤ m₁) (hs : s ≤ m₂)

/-- Operators have one output per small packet and per ordinary tag. -/
abbrev WindowOperator (ι K : Type) [Field K]
    (p A N x y M₁ M₂ L B t J C D : ℕ) :=
  Operator ι K (Probe M₁ M₂ L B t C D) (Tag x y J) p A N

/-- An exact identity for the chosen target and a family of identities
indexed by the helper modulus. -/
structure Bundle (L B k t J C D : ℕ)
    (Φ : WindowOperator ι K p A N (r+1) (s+1) (m₁+r) (m₂+s) L B t J C D) : Prop where
  target : ∀ {I O R S : Type} (input : I → R) (output : O → S) (source : R → Mask)
      (base : S → Mask) (Z : Label (r+1) (s+1) → Channel ι → Matrix O I ℤ)
      (c : Label (r+1) (s+1) → Channel ι → K),
    let z := (targetGrid h H hr hs ℤ).point
    let F := interpolation (r+1) (s+1) J
    Φ.Target (base ∘ output)
      (packetBank p N A K input output source (shifted ι z base) Z c) k
      (actual K z F (primary (m₁+r) (m₂+s) L B t C D) J) (ideal K z F J)
  helper : ∀ {q : ℕ} (hq : 0 < q) (hcop : q.Coprime g)
      {I O R S : Type} (input : I → R) (output : O → S) (source : R → Mask)
      (base : S → Mask) (Z : Label (r+1) (s+1) → Channel ι → Matrix O I ℤ)
      (c : Label (r+1) (s+1) → Channel ι → K),
    let z := (helperGrid h H hr hs ℤ hq hcop).point
    let F := interpolation (r+1) (s+1) J
    Φ.Helper (base ∘ output)
      (packetBank p N A K input output source (shifted ι z base) Z c) k
      (actual K z F (difference (m₁+r) (m₂+s) L B k t J C D) J)

variable {L B k t J C D : ℕ}
variable [Fintype (Subtype (Products.firstRows (m₁+r) (m₂+s) L B t D))]
variable [Fintype (Subtype (Products.secondRows (m₁+r) (m₂+s) L B t C))]
variable {V : Tag (r+1) (s+1) J → Probe (m₁+r) (m₂+s) L B t C D → Pool ι K}

theorem bundle_of_decodes
    (hv : ∀ i, Decodes k J (m₁+r) (m₂+s) (Majority.exponent B k t J D) (C*t*p)
      (targetLift h H hr hs K p) i (V i))
    (hd : A + C*t*p ≤ N) (hA : 4*A ≤ J*p) :
    Bundle h H hr hs L B k t J C D (operator A N V) := by
  constructor
  · intro I O R S input output source base Z c
    exact rectangle_target hv hd hA (interpolation _ _ _) input output source base _ Z c
      (funext fun i => funext fun j =>
        Products.Center.map_grid _ _ (Int.castRingHom K) i j)
      (targetLift_cast h H hr hs K)
  · intro q hq hcop I O R S input output source base Z c
    exact rectangle_helper hv hd hA (interpolation _ _ _) input output source base
      (helperLift h H hr hs K p hq hcop) _ Z c
      (funext fun i => funext fun j =>
        Products.Center.map_grid _ _ (Int.castRingHom K) i j)
      (helperLift_cast h H hr hs K hq hcop)

end Singmaster.Decoder
