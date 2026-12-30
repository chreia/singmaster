module

public import Wide.Growing.Apply
public import Wide.Growing.Columns.Direct

/-!
# Polarizing the two families of ordinary columns

Each contraction has the same weighted degree bound as its entries.
Polarization sends its translated order to the signed integer centers and
provides a separate degree bound for each output channel.
-/

@[expose] public section

namespace Singmaster.Growing

open Decoder (AtWide Channel RowIndex TargetWide HelperWide orderIdeal)
open Majority (Weighted weightFiltration)
open Polarization.Witt (Scalar Polarizes weight shift signed)

variable {ι β X Y X' Y' : Type} {p D q L J m e : ℕ}
variable {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]

/-- Order of the target residuals at the original centers. -/
def TargetOrder [DecidableEq X] [DecidableEq Y] (p L : ℕ) [Fact p.Prime]
    (g : Products.Grid X Y (ZMod p)) (y : X × Y → ι → ℤ)
    (W : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Scalar ι (ZMod p)) : Prop :=
  ∀ i j, shift p (fun c => (y j.1 c : Graph.W p (ZMod p)))
    ((∑ s, g.S₁ J r₁ r₂ j s • W i s) - if j = i then 1 else 0) ∈
      orderIdeal (ZMod p) (weight p) (L+1)

/-- Order of the helper differences at the original centers. -/
def HelperOrder (p L m e : ℕ) [Fact p.Prime]
    (z : Products.Grid X' Y' (ZMod p)) (y : X' × Y' → ι → ℤ)
    (W : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Scalar ι (ZMod p)) : Prop :=
  ∀ i j, shift p (fun c => (y j.1 c : Graph.W p (ZMod p)))
    (∑ s, (z.S₁ J r₁ r₂ j - z.S₂ m e J r₁ r₂ j) s • W i s) ∈
      orderIdeal (ZMod p) (weight p) (L+1)

private theorem weighted_linear {E K : Type} [Fintype E] [CommRing K]
    {F : E → Scalar ι K} (hw : ∀ s, Weighted (weight p) D (F s)) (u : E → K) :
    Weighted (weight p) D (∑ s, u s • F s) := by
  apply (weightFiltration K (weight p)).sum
  intro s _ a ha
  exact hw s a (MvPolynomial.support_smul ha)

variable [Fintype ι] [Fact p.Prime] {A : Channel β → ι → ℤ}
    {T : Scalar ι (ZMod p) →ₗ[ZMod p] Scalar (Channel β) (ZMod p)}
    {W : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Scalar ι (ZMod p)}

theorem push_at (h : Polarizes A D q p T) {y : ι → ℤ} {F : Scalar ι (ZMod p)}
    (hw : Weighted (weight p) D F)
    (ho : shift p (fun c => (y c : Graph.W p (ZMod p))) F ∈
      orderIdeal (ZMod p) (weight p) (L+1)) :
    AtWide p (2*q*p) L (fun b => ∑ c, A b c * y c) (T F) := by
  refine ⟨h.split hw, ?_⟩
  have hs : (fun b => ((∑ c, A b c * y c : ℤ) : Graph.W p (ZMod p))) =
      signed A (fun c => (y c : Graph.W p (ZMod p))) := by
    funext b
    simp only [signed, Int.cast_sum, Int.cast_mul]
  rw [hs]
  exact h.high _ hw ho

theorem push_target [DecidableEq X] [DecidableEq Y]
    {g : Products.Grid X Y (ZMod p)} {y : X × Y → ι → ℤ}
    (h : Polarizes A D q p T)
    (hw : ∀ i s, Weighted (weight p) D (W i s)) (ho : TargetOrder p L g y W) :
    TargetWide p (2*q*p) L g (fun j b => ∑ c, A b c * y j c) (fun i s => T (W i s)) := by
  intro i j
  let B := weightFiltration (ZMod p) (weight (ι := ι) p)
  have he : Weighted (weight p) D (if j = i then (1 : Scalar ι (ZMod p)) else 0) := by
    split
    · exact B.mono B.one (Nat.zero_le D)
    · exact B.zero D
  have hf := B.minus (weighted_linear (hw i) (g.S₁ J r₁ r₂ j)) he
  simpa only [map_sub, map_sum, map_smul, apply_ite T, h.one, map_zero] using
    push_at h hf (ho i j)

theorem push_helper {z : Products.Grid X' Y' (ZMod p)} {y : X' × Y' → ι → ℤ}
    (h : Polarizes A D q p T)
    (hw : ∀ i s, Weighted (weight p) D (W i s)) (ho : HelperOrder p L m e z y W) :
    HelperWide p (2*q*p) L m e z (fun j b => ∑ c, A b c * y j c) (fun i s => T (W i s)) := by
  intro i j
  have hf := weighted_linear (hw i) (z.S₁ J r₁ r₂ j - z.S₂ m e J r₁ r₂ j)
  simpa only [map_sum, map_smul] using push_at h hf (ho i j)

end Singmaster.Growing
