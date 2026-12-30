module

public import Wide.Growing.Rows
public import Wide.Growing.Bundle
public import Wide.FixedWide.Centers

/-!
# From joint order to one common operator

The same polarization works on all entries of the decoder. The short
axis has a single label even after expansion of its width.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Growing

open Products FixedWide
open Polarization.Witt (Polarizes Scalar)
open Products.Plan.BankReady (Channels)
open Decoder (TargetWide HelperWide)

variable {σ : Plan} {x y M N a k t c p : ℕ} [Fact p.Prime]
    {G : FixedWide.Family x t M k a}
    {A : Channels σ → Inputs a → ℤ}
    {T : Scalar (Inputs a) (ZMod p) →ₗ[ZMod p] Scalar (Channels σ) (ZMod p)}

theorem cast_points (G : FixedWide.Family x t M k a) :
    Rectangle.castPoint (ZMod p) (G.rows 1).point = (G.ordinary (ZMod p)).point :=
  funext fun i => funext fun j => G.cast_ordinary _ i j

theorem Units.witness (h : Units σ c p G)
    (hr : σ.Ready t) (hc : 1000*(c+σ.D+1) ≤ σ.C)
    (hx : Function.Injective (G.ordinary (ZMod p)).x)
    (hM : x ≤ M) (hka : 0 < k*a) (hy : y = 1) (hN : N = k*a)
    (hp : Polarizes A (bracket σ t c*p) (aperture σ t) p T)
    [Fintype (Subtype (Products.firstRows M N σ.e σ.blocks (σ.power t) σ.D))]
    [Fintype (Subtype (Products.secondRows M N σ.e σ.blocks (σ.power t) σ.C))] :
    ∃ V : Rectangle.Tag x y (σ.jet t) →
          Probe M N σ.e σ.blocks (σ.power t) σ.C σ.D → Scalar (Channels σ) (ZMod p),
      (∃ g : Grid (Fin x) (Fin y) (ZMod p),
        Rectangle.castPoint (ZMod p) (G.rows y).point = g.point ∧
        TargetWide p (2*aperture σ t*p) (joint σ t*p) g (G.signs y A) V) ∧
      ∀ {u : ℕ} (F : FixedWide.Family x u M k a), ∃ g : Grid (Fin x) (Fin y) (ZMod p),
        Rectangle.castPoint (ZMod p) (F.rows y).point = g.point ∧
        HelperWide p (2*aperture σ t*p) (joint σ t*p) M (divisor σ t) g (F.signs y A) V := by
  subst y N
  obtain ⟨W,hw,ht,hh⟩ := h.rows hr hc hx hM hka
  refine ⟨fun i s => T (W i s),⟨G.ordinary _,cast_points G,?_⟩,?_⟩
  · have he := push_target hp hw ht
    exact he
  · intro u F
    refine ⟨F.ordinary _,cast_points F,?_⟩
    have he := push_helper hp hw (hh F)
    exact he

end Singmaster.Growing
