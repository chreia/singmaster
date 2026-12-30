/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card

/-!
The definition of solutions and the proposition below follow
Google DeepMind, FormalConjectures/Wikipedia/Singmaster.lean,
commit afa871bc41c37d66121cea679f4e2c3553ac5e7a.
This file adds the finite left half and its elementary properties.
-/

@[expose] public section

namespace Singmaster

/--
The set of pairs (n, k) representing the solutions to the equation
`Nat.choose n k = t` for a given `t`, under the constraint `1 ≤ k < n`.
-/
def countedPairs (t : ℕ) : Set (ℕ × ℕ) :=
  {(n, k) | 1 ≤ k ∧ k < n ∧ Nat.choose n k = t}

/-- The proposition in the official theorem, with the same solution set. -/
def Target : Prop := ∃ (C : ℕ), ∀ (t : ℕ), t > 1 →
    (Singmaster.countedPairs t).Finite ∧ (Singmaster.countedPairs t).ncard ≤ C

def Rep (t n m : ℕ) : Prop := 0 < m ∧ m < n ∧ n.choose m = t

def Left (t n m : ℕ) : Prop := Rep t n m ∧ 2 * m ≤ n

instance (t n m : ℕ) : Decidable (Left t n m) := by
  unfold Left Rep
  infer_instance


private theorem first_column_le {m n : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n) :
    n.choose 1 ≤ n.choose m := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem Left.row_le {t n m : ℕ} (h : Left t n m) : n ≤ t := by
  rw [← h.1.2.2]
  simpa using first_column_le h.1.1 h.2

private theorem lt_choose {n N m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hn : n < N) :
    n.choose m < N.choose m := by
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose m (show n + 1 ≤ N from hn))
  rw [Nat.choose_succ_left n m hm]
  have hp : 0 < n.choose (m - 1) := Nat.choose_pos (by omega)
  omega

theorem Left.unique_row {t n N m : ℕ} (h : Left t n m) (h' : Left t N m) : n = N := by
  rcases lt_trichotomy n N with hlt | heq | hgt
  · exact ((lt_choose h.1.1 h.1.2.1.le hlt).ne (h.1.2.2.trans h'.1.2.2.symm)).elim
  · exact heq
  · exact ((lt_choose h'.1.1 h'.1.2.1.le hgt).ne (h'.1.2.2.trans h.1.2.2.symm)).elim

open Finset

def leftPairs (t : ℕ) : Finset (ℕ × ℕ) :=
  ((range (t + 1)) ×ˢ (range (t + 1))).filter fun p => Left t p.1 p.2

@[simp] theorem mem_leftPairs {t n m : ℕ} : (n, m) ∈ leftPairs t ↔ Left t n m := by
  simp only [leftPairs, mem_filter, mem_product, mem_range]
  exact ⟨And.right, fun h => ⟨⟨Nat.lt_succ_of_le h.row_le,
    Nat.lt_succ_of_le (h.1.2.1.le.trans h.row_le)⟩, h⟩⟩

end Singmaster
