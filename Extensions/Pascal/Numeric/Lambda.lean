module

public import Pascal.Numeric.API
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

noncomputable section
namespace Singmaster.Numeric

open ArithmeticFunction
open scoped ArithmeticFunction

def LambdaCancel (T : ℕ) (P : ℝ) : Prop :=
  ∀ {a b : ℝ} {j l : ℕ},
    1 ≤ j → 1 ≤ l → 1000*j ≤ T → 1000*l ≤ T →
    P ^ (4/(T:ℝ)) ≤ |a| → |a| ≤ P ^ ((T:ℝ)/1000) →
    |b| ≤ |a| * P ^ (-4/(T:ℝ)) →
    ‖∑ n ∈ band P, ((Λ n : ℝ) : ℂ) * eC (phase P a b j l n)‖ ≤ P * eps T / 4

end Singmaster.Numeric
