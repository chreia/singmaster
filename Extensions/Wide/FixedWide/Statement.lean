module

public import Wide.FixedWide.Family
public import Pascal.Decoder.OrdinaryJets
public import Wide.Polarization.Witt.Series

/-!
# A normalized scalar pair in ordinary variables and coded Witt variables
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Graph Decoder Majority Polarization.Witt MvPolynomial

abbrev DigitPoly (a : ℕ) (K : Type) [CommRing K] := Scalar (Inputs a) K
abbrev Mixed (a : ℕ) (K : Type) [CommRing K] := MvPolynomial (Fin 4) (DigitPoly a K)

variable {a M k L t T J D c p : ℕ}

def ordinaryCenter (z : Inputs a → ℤ) {K : Type} [CommRing K] : Fin 4 → DigitPoly a K :=
  fun i => (z (.inr i) : DigitPoly a K)

def codeCenter (p : ℕ) [Fact p.Prime] (z : Inputs a → ℤ) {K : Type} [CommRing K] [CharP K p] :
    Inputs a → W p K := fun i => (z i : W p K)

def testCoeff {K : Type} [CommRing K] (z : Inputs a → ℤ) (F : Mixed a K)
    (i : Products.Exp4) : DigitPoly a K :=
  (Products.shift (ordinaryCenter z) F).coeff i

def Agrees (p J : ℕ) [Fact p.Prime] {K : Type} [CommRing K] [CharP K p]
    (z : Inputs a → ℤ) (F G : Mixed a K) : Prop :=
  ∀ i : Products.Jet J, shift p (codeCenter p z) (testCoeff z (F-G) i.1) ∈
    orderIdeal K (weight p) (J*p+1)

def cost (k D U : ℕ) := 16*(k+1)*(D+U+400)

structure Normalized (p M k L T J c d : ℕ) [Fact p.Prime]
    {K : Type} [CommRing K] [CharP K p] (z : Inputs a → ℤ) (A B H : Mixed a K) : Prop where
  div : B = Products.P M (X 0)^(d*T - 2*J) * H
  ordA : Weighted (Products.weights4 M (k*a) L)
    (lowCost T J c d * Products.scale4 M (k*a) L) A
  ordB : Weighted (Products.weights4 M (k*a) L)
    (c*T * Products.scale4 M (k*a) L) B
  ordH : Weighted (Products.weights4 M (k*a) L)
    (c*T * Products.scale4 M (k*a) L) H
  witA : ∀ i, Weighted (weight p) (c*T*p) (A.coeff i)
  witB : ∀ i, Weighted (weight p) (c*T*p) (B.coeff i)
  witH : ∀ i, Weighted (weight p) (c*T*p) (H.coeff i)
  agree : ∀ {x t : ℕ} (F : Family x t M k a) (i : Fin x × Fin 1), Agrees p J (F.input i) A B
  unit : Agrees p J z A 1

end Singmaster.FixedWide
