module

public import Pascal.Decoder.Grid

/-!
# Existence of simultaneous decoding rows
-/

@[expose] public section

namespace Singmaster.Decoder

open Majority Graph Pair MvPolynomial
open Products (Exp4 weights4 scale4 WeightedRow)

variable {K ι A B : Type} [Field K]
variable {m n L k t J c d p D U : ℕ}
variable {r₁ r₂ : Exp4 → Prop}
variable [DecidableEq ι] [Fintype ι] [Fact p.Prime] [CharP K p]
variable [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]

/-- Simultaneously produce every row. The same matrix works on all helper
grids admitting a compatible lift. -/
theorem exists_decoder
    (b : Budget (Fintype.card ι) k t J c (D + 382)) (s : Slack t J D U c L)
    (hm : 0 < m) (hn : 0 < n)
    {f g : Contact.Jet K} (h : Paired p m n D U f g)
    {G : Products.Grid A B K} (a : Lift p m n G)
    (hx : Function.Injective G.x) (hy : Function.Injective G.y)
    (hfit : Products.Fits (weights4 m n L) (scale4 m n L) (Fintype.card A) (Fintype.card B))
    (hne : ∀ i, wEval (a.point i) f ≠ 0)
    (h₁ : ∀ i, WeightedRow (weights4 m n L)
      (firstLimit (Fintype.card ι) t (D + 382) m n L) i → r₁ i)
    (h₂ : ∀ i, WeightedRow (weights4 m n L)
      (secondLimit (Fintype.card ι) t c m n L) i → r₂ i) :
    ∃ V : ((A × B) × Products.Jet J) → RowIndex r₁ r₂ → Pool ι K,
      ∀ i, Decodes k J m n (exponent (Fintype.card ι) k t J (D + 382)) (c * t * p) a i (V i) := by
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨P, hp, he⟩ := G.exists_selector hx hy i.1 i.2.1 i.2.2
  have hw := Products.weighted_of_support hp hfit
  obtain ⟨F, H, hR⟩ := exists_repeated b s hm hn h (a.graph i.1) (hne i.1) hw
  exact ⟨pack r₁ r₂ F H, hR.decodes (a := a) (i := i) he
    (fun j hj => h₁ j (hR.low j hj)) (fun j hj => h₂ j (hR.high j hj))⟩

/-- The two row predicates at the indicated cutoffs. -/
def firstRows (N t d m n L : ℕ) : Exp4 → Prop :=
  WeightedRow (weights4 m n L) (firstLimit N t d m n L)

def secondRows (N t c m n L : ℕ) : Exp4 → Prop :=
  WeightedRow (weights4 m n L) (secondLimit N t c m n L)

theorem firstRows_finite (N t d : ℕ) (hm : 0 < m) (hn : 0 < n) (hL : 0 < L) :
    {s | firstRows N t d m n L s}.Finite :=
  Products.weightedRows_finite (Products.weights4_pos hm hn hL) _

theorem secondRows_finite (N t c : ℕ) (hm : 0 < m) (hn : 0 < n) (hL : 0 < L) :
    {s | secondRows N t c m n L s}.Finite :=
  Products.weightedRows_finite (Products.weights4_pos hm hn hL) _

end Singmaster.Decoder
