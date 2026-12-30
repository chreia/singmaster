module

public import Wide.FixedWide.Joint

/-!
# The two degree filtrations under the digit substitution
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Contact Graph Pair Decoder Majority Polarization.Witt MvPolynomial Slot
open Products (weights4 scale4)

variable {K : Type} [Field K] {p a M k L A B : ℕ} [Fact p.Prime] [CharP K p]
    {F : Jet K}

theorem substitute_base (p a : ℕ) [Fact p.Prime] [CharP K p] (j : Fin 4) :
    substitute p a (X (baseSlot j) : Jet K) = (unpack (coordinate p) j).lo :=
  congrArg W.lo (substitute_var (K := K) (p := p) (a := a) j)

theorem substitute_top (p a : ℕ) [Fact p.Prime] [CharP K p] (j : Fin 4) :
    substitute p a (X (topSlot j) : Jet K) = (unpack (coordinate p) j).hi :=
  congrArg W.hi (substitute_var (K := K) (p := p) (a := a) j)

theorem ordinary_action (p a M k L : ℕ) [Fact p.Prime] [CharP K p] (s : Increment) :
    Weighted (ordinaryGrade a M (k*a) L) (rowGrade p a M k L s)
      (substitute p a (X s : Jet K)) := by
  have h := ordinary_combined K p a M (k*a) L
  rw [WBound, Nat.add_zero] at h
  rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [substitute_base]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact weighted_X K (ordinaryGrade a M (k*a) L) (.inr 0,false)
    · exact h.1
    · exact weighted_X K (ordinaryGrade a M (k*a) L) (.inr 2,false)
    · exact weighted_X K (ordinaryGrade a M (k*a) L) (.inr 3,false)
  · rw [substitute_top]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact weighted_X K (ordinaryGrade a M (k*a) L) (.inr 0,true)
    · exact h.2
    · exact weighted_X K (ordinaryGrade a M (k*a) L) (.inr 2,true)
    · exact weighted_X K (ordinaryGrade a M (k*a) L) (.inr 3,true)

theorem active_action (p a : ℕ) [Fact p.Prime] [CharP K p] (s : Increment) :
    Weighted (activeGrade a p) (freeGrade p s)
      (substitute p a (X s : Jet K)) := by
  have h := active_combined K p a
  rw [WBound, Nat.mul_one] at h
  rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [substitute_base]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact weighted_X K (activeGrade a p) (.inr 0,false)
    · exact h.1
    · exact weighted_X K (activeGrade a p) (.inr 2,false)
    · exact weighted_X K (activeGrade a p) (.inr 3,false)
  · rw [substitute_top]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact weighted_X K (activeGrade a p) (.inr 0,true)
    · exact h.2
    · exact weighted_X K (activeGrade a p) (.inr 2,true)
    · exact weighted_X K (activeGrade a p) (.inr 3,true)

def widthCost (A B k : ℕ) := A*k + 5*B

theorem substituted (h : Second.Tight p M k A B F) (hM : 0 < M) (hL : 2*B ≤ L) (a : ℕ) :
    Weighted (ordinaryGrade a M (k*a) L) ((A+1)*scale4 M (k*a) L*p) (substitute p a F) ∧
    Weighted (activeGrade a p) (widthCost A B k*p) (substitute p a F) :=
  ⟨weighted_map (tight_row h hL a) (weightFiltration K (ordinaryGrade a M (k*a) L))
      (substitute p a) (fun r => by rw [substitute_C]; exact weighted_C _ _)
      (ordinary_action p a M k L),
    weighted_map (tight_free h hM) (weightFiltration K (activeGrade a p))
      (substitute p a) (fun r => by rw [substitute_C]; exact weighted_C _ _)
      (active_action p a)⟩

end Singmaster.FixedWide
