module

public import Pascal.MixedPair.API
public import Wide.FixedWide.Normalized
public import Pascal.Decoder.Block

/-!
# The two-slot chart on four integral coordinates

The ordinary interpolation coordinates and the Witt coordinates have
the same four indices. The unused input of the general signed expansion
is set to zero.
-/

@[expose] public section

noncomputable section
namespace Singmaster.MixedDecoder

open Contact Graph Decoder Majority FixedWide Polarization.Witt MvPolynomial

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

def embed (p : ℕ) [Fact p.Prime] [CharP K p] : Jet K →+* DigitPoly 0 K :=
  eval₂Hom C (coordinates fun i => coordinate p (.inr i : Inputs 0))

@[simp] theorem embed_C (z : K) : embed p (C z) = C z := eval₂Hom_C _ _ _

theorem embed_var (i : Fin 4) :
    W.map (embed p) (varW p i : W p (Jet K)) = coordinate p (.inr i : Inputs 0) := by
  ext <;> simp [embed, varW]

@[simp] theorem embed_base (i : Fin 4) :
    embed p (X (baseSlot i) : Jet K) = X (.inr i,false) :=
  congrArg W.lo (embed_var i)

@[simp] theorem embed_top (i : Fin 4) :
    embed p (X (topSlot i) : Jet K) = X (.inr i,true) :=
  congrArg W.hi (embed_var i)

def frame (K : Type) [Field K] (p M L : ℕ) [Fact p.Prime] [CharP K p] :
    Frame K (Mixed 0 K) M M L where
  c := codedChart K p 0 M M L
  w := C.comp (embed p)
  u := X
  div := rfl
  constO _ := weighted_C _ _
  constW k := by
    rw [RingHom.comp_apply,embed_C]
    exact Filtration.coefficients_C (weightFiltration K (weight p)) (weighted_C _ _)
  base j := by
    rw [RingHom.comp_apply,embed_base]
    exact codedBase K p 0 M M L j
  topO _ := weighted_C _ _
  topW j := by
    rw [RingHom.comp_apply,embed_top]
    exact Filtration.coefficients_C (weightFiltration K (weight p))
      (weighted_X K (weight p : Inputs 0 × Bool → ℕ) (.inr j,true))

def input (z : Fin 4 → ℤ) : Inputs 0 → ℤ := Sum.elim (fun _ => 0) z

@[simp] theorem input_apply (z : Fin 4 → ℤ) (j : Fin 4) : input z (.inr j) = z j := rfl

def point (p : ℕ) [Fact p.Prime] [CharP K p] (z : Fin 4 → ℤ) : Fin 4 → W p K :=
  fun i => (z i : W p K)

end Singmaster.MixedDecoder
