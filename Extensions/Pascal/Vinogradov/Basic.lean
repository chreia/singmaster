module

public import Pascal.Numeric.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Tuples and their power sums

All entries start at zero. The jth coordinate of the moment vector
records the power sum of order j+1.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Finset

def tuples (s N : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun _ => Finset.range N

def moment (k : ℕ) {s : ℕ} (x : Fin s → ℕ) (j : Fin k) : ℕ :=
  ∑ i, (x i)^(j.val+1)

def J (k s N : ℕ) : ℕ :=
  (((tuples s N) ×ˢ (tuples s N)).filter fun xy => moment k xy.1 = moment k xy.2).card

def K (k : ℕ) := k*(k+1)/2

variable {s N : ℕ}

@[simp] theorem mem_tuples {x : Fin s → ℕ} : x ∈ tuples s N ↔ ∀ i, x i < N := by
  simp [tuples]

@[simp] theorem card_tuples (s N : ℕ) : (tuples s N).card = N^s := by
  simp [tuples, Fintype.card_piFinset]

end Singmaster.Vinogradov
