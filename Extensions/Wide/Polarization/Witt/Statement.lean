module

public import Pascal.Graph.Witt
public import Wide.Polarization.Linear.API

/-!
# Weighted polynomial extension on two Witt coordinates

Translation takes place in each length-two Witt group. The channel condition is
an individual support bound, which also applies when the other channels are
unrestricted in a coefficient test.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

abbrev Scalar (ι K : Type) [CommRing K] := MvPolynomial (ι × Bool) K

variable {ι σ K : Type} [CommRing K]

def weight (p : ℕ) (j : ι × Bool) : ℕ :=
  if j.2 then p else 1

def sector (p : ℕ) (e : ι × Bool →₀ ℕ) (i : ι) : ℕ :=
  e (i, false) + p * e (i, true)

def pick {p : ℕ} (x : W p K) (b : Bool) : K :=
  if b then x.hi else x.lo

def coordinate (p : ℕ) (i : ι) : W p (Scalar ι K) :=
  ⟨X (i, false), X (i, true)⟩

def shift (p : ℕ) [Fact p.Prime] [CharP K p] (a : ι → W p K) :
    Scalar ι K →+* Scalar ι K :=
  eval₂Hom C (fun j => pick (W.map C (a j.1) + coordinate p j.1) j.2)

def signed [Fintype ι] {p : ℕ} [Fact p.Prime] [CharP K p] (A : σ → ι → ℤ)
    (a : ι → W p K) (b : σ) : W p K :=
  ∑ i, (A b i : W p K) * a i

/-- Extension through weighted degree D, with aperture q in each channel. -/
structure Polarizes [Fintype ι] (A : σ → ι → ℤ) (D q p : ℕ) [Fact p.Prime]
    (T : Scalar ι (ZMod p) →ₗ[ZMod p] Scalar σ (ZMod p)) : Prop where
  one : T 1 = 1
  graded {F : Scalar ι (ZMod p)} {d : ℕ} :
    d ≤ D → F.IsWeightedHomogeneous (weight p) d → (T F).IsWeightedHomogeneous (weight p) d
  channel {F : Scalar ι (ZMod p)} :
    F.weightedTotalDegree (weight p) ≤ D → ∀ e ∈ (T F).support, ∀ b, sector p e b < 2*q*p
  translate {F : Scalar ι (ZMod p)} :
    F.weightedTotalDegree (weight p) ≤ D → ∀ a : ι → W p (ZMod p),
      shift p (signed A a) (T F) = T (shift p a F)

/-- The uniform polarization assertion for fixed channel data. -/
def Extension [Fintype ι] (A : σ → ι → ℤ) (D q : ℕ) : Prop :=
  ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    ∃ T : Scalar ι (ZMod p) →ₗ[ZMod p] Scalar σ (ZMod p), Polarizes A (D*p) q p T


end Singmaster.Polarization.Witt

