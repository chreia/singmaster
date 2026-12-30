module

public import Pascal.Numeric.API
public import Pascal.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Separation on a single prime interval
-/

@[expose] public section
noncomputable section
namespace Singmaster.Numeric

def entries (N M n m : ℕ) : Fin 6 → ℕ := ![m, n-m, N, M, N-M, n]

def J (C : ℕ) : ℕ := 100*C+1
def D (T : ℕ) (P : ℝ) : ℝ := P^(50/(T:ℝ))

structure Window (T : ℕ) (P : ℝ) (C X : ℕ) (u : Fin 6 → ℕ) : Prop where
  rate : T = 1000000*C
  cpos : 1 ≤ C
  xpos : 1 < X
  low : ∀ i, X ≤ u i
  high : ∀ i, u i ≤ X^C
  power : P^50 ≤ (X:ℝ)
  tail : (X:ℝ)^C < P^(J C)
  first : D T P ≤ (X:ℝ)/P
  limit : 2*(freq T:ℝ)*(X:ℝ)^C ≤ P^((T:ℝ)/1000)
  tiny : 1 / D T P ≤ eta T
  margin : (freq T:ℝ) * P^(4/(T:ℝ)) ≤ D T P
  large : 1 < D T P
  size : ∀ i (j : ℕ), 1 ≤ j → j ≤ J C →
    (u i:ℝ)/P^j ≤ 1 / D T P ∨ D T P ≤ (u i:ℝ)/P^j
  gap : ∀ i k,
    |(u i:ℝ)-u k|/P ≤ 1 / D T P ∨ D T P ≤ |(u i:ℝ)-u k|/P
  ratio : ∀ i k (j : ℕ), 2 ≤ j → j ≤ J C →
    ((u i:ℝ)/P^j) * D T P ≤ (u k:ℝ)/P ∨ ((u k:ℝ)/P) * D T P ≤ (u i:ℝ)/P^j

end Singmaster.Numeric
