module

public import Pascal.Pair.Atoms
public import Pascal.Collapse.API

/-!
# Two representatives for the mixed product graph

The second product has total degree M and involves both base variables.
The first product still supplies the distinguished divisor.
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Graph Singmaster.Pair MvPolynomial

def Paired {K : Type*} [CommRing K] (p M A B c D U : ℕ) [Fact p.Prime] [CharP K p]
    (a b : Jet K) : Prop :=
  Controlled p M M (D+376) U a ∧ Controlled p M M U U b ∧
    (q₁ p M)^(D+382) ∣ b ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R),
      Collapse.OnGraph p M A B c ψ → ψ a = ψ b

def pairBudget (N D : ℕ) := 2*N + D + 300000

def multiplierBudget (E D : ℕ) := 382 + 2*(4*D+4*E) + E

def totalBudget (E D : ℕ) := pairBudget (multiplierBudget E D) D

theorem totalBudget_lower (E D : ℕ) : D+382 ≤ totalBudget E D := by
  unfold totalBudget pairBudget
  omega

theorem totalBudget_eq (E D : ℕ) : totalBudget E D = 18*E + 17*D + 300764 := by
  unfold totalBudget pairBudget multiplierBudget
  ring

variable {K : Type*} [Field K] {p M A B c D U : ℕ} [Fact p.Prime] [CharP K p]
  {a b : Jet K}

namespace Paired

theorem bounds (hm : 0 < M) (hU : D+376 ≤ U)
    (h : Paired p M A B c D U a b) (i : Increment) :
    a.degreeOf i ≤ U * width p M M i ∧ b.degreeOf i ≤ U * width p M M i :=
  ⟨h.1.to_width hm hm hU le_rfl i, h.2.1.to_width hm hm le_rfl le_rfl i⟩

/-- Removing the forced power does not increase any individual degree.
Choose the zero quotient explicitly when the second representative vanishes. -/
theorem quotient (hm : 0 < M) (h : Paired p M A B c D U a b) :
    ∃ L : Jet K, b = q₁ p M ^(D+382) * L ∧
      ∀ i, L.degreeOf i ≤ U * width p M M i := by
  by_cases hb : b = 0
  · exact ⟨0, by simp [hb], by simp⟩
  obtain ⟨L,hL⟩ := h.2.2.1
  refine ⟨L,hL,?_⟩
  intro i
  have hd := h.2.1.to_width hm hm le_rfl le_rfl i
  rw [hL] at hb hd
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)] at hd
  exact (Nat.le_add_left _ _).trans hd

/-- The same quotient works at all centers and all compatible evaluations. -/
theorem quotient_nonzero (hm : 0 < M) (h : Paired p M A B c D U a b) :
    ∃ L : Jet K, b = q₁ p M ^(D+382) * L ∧
      (∀ i, L.degreeOf i ≤ U * width p M M i) ∧
      ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), Collapse.OnGraph p M A B c ψ →
        ψ a ≠ 0 → ψ b ≠ 0 ∧ ψ L ≠ 0 := by
  obtain ⟨L,hL,hd⟩ := h.quotient hm
  refine ⟨L,hL,hd,?_⟩
  intro R _ _ ψ hψ ha
  rw [h.2.2.2 ψ hψ] at ha
  refine ⟨ha, ?_⟩
  rw [hL, map_mul] at ha
  exact right_ne_zero_of_mul ha

end Paired

end Singmaster.MixedPair
