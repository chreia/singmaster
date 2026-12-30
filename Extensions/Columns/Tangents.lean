module

public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Integral tangent vectors for fixed separated equations

This is the precise short-vector input to the fixed pair argument.
-/

@[expose] public section

namespace Singmaster.Affine

open Polynomial

/-- At large positive solutions, a tangent has integral components
with the second component bounded by the second coordinate times
an arbitrarily small power of the first. -/
def IntegralTangents : Prop :=
  ∀ f g : ℤ[X], ∀ B : ℕ, 2 ≤ B → ∃ C : ℕ, ∀ x y : ℕ,
    C ≤ x → 0 < y → y ≤ x → f.eval (x:ℤ) = g.eval (y:ℤ) →
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧
      f.derivative.eval (x:ℤ) * u = g.derivative.eval (y:ℤ) * v ∧
      v.natAbs ^ B ≤ x * y ^ B

end Singmaster.Affine

