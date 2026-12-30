module

public import Pascal.MixedDecoder.Rows
public import Wide.Growing.Bundle

/-!
# One choice of rows for all helper grids
-/

@[expose] public section
noncomputable section

namespace Singmaster.MixedDecoder

open Products FixedWide Growing
open Polarization.Witt (Polarizes Scalar)
open Products.Plan.BankReady (Channels)
open Decoder (TargetWide HelperWide)
open Displacement (Rows ordinary)

variable {σ : Plan} {e N M a b c t C₀ p : ℕ} [Fact p.Prime] {G : Rows e}
    {A : Channels σ → Inputs 0 → ℤ}
    {T : Scalar (Inputs 0) (ZMod p) →ₗ[ZMod p] Scalar (Channels σ) (ZMod p)}

def signedInputs (G : Rows e) (A : Channels σ → Inputs 0 → ℤ) (j : Fin (e+1) × Fin (e+1))
    (k : Channels σ) := ∑ i, A k i * inputs G j i

theorem Units.witness (h : Units σ t M a b c C₀ p G)
    (hr : σ.Ready t) (hc : 1000*(C₀+σ.D+1) ≤ σ.C)
    (hx : Function.Injective (ordinary (ZMod p) G).x)
    (hy : Function.Injective (ordinary (ZMod p) G).y) (hM : e+1 ≤ M) (hN : N = M)
    (hp : Polarizes A (bracket σ t C₀*p) (aperture σ t) p T)
    [Fintype (Subtype (Products.firstRows N N σ.e σ.blocks (σ.power t) σ.D))]
    [Fintype (Subtype (Products.secondRows N N σ.e σ.blocks (σ.power t) σ.C))] :
    ∃ V : Entry e (σ.jet t) →
          Probe N N σ.e σ.blocks (σ.power t) σ.C σ.D → Scalar (Channels σ) (ZMod p),
      TargetWide p (2*aperture σ t*p) (joint σ t*p) (ordinary (ZMod p) G) (signedInputs G A) V ∧
      ∀ (F : Rows e), (∀ i, Center M a b c ((ordinary ℤ F).point i)) →
        HelperWide p (2*aperture σ t*p) (joint σ t*p) N (divisor σ t)
          (ordinary (ZMod p) F) (signedInputs F A) V := by
  subst N
  obtain ⟨W,hw,ht,hh⟩ := h.rows hr hc hx hy hM
  exact ⟨fun i s => T (W i s),push_target hp hw ht,fun F hF => push_helper hp hw (hh F hF)⟩

end Singmaster.MixedDecoder
