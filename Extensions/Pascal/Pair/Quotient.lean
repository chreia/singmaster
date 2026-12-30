module

public import Pascal.Pair.Main

/-!
# Degree control and target values after removing the distinguished factor
-/

@[expose] public section

namespace Singmaster.Pair

open Singmaster.Contact Singmaster.Graph Singmaster.Products MvPolynomial

theorem totalBudget_lower (A D : ℕ) : D+382 ≤ totalBudget A D := by
  unfold totalBudget pairBudget
  omega

theorem totalBudget_eq (A D : ℕ) : totalBudget A D = 18*A + 5*D + 300764 := by
  unfold totalBudget pairBudget multiplierBudget
  ring

variable {K : Type*} [Field K] {p m n D U g : ℕ} [Fact p.Prime] [CharP K p]
    {a b : Jet K}

namespace Paired

theorem bounds (hm : 0 < m) (hn : 0 < n) (hU : D+376 ≤ U)
    (h : Paired p m n D U a b) (i : Increment) :
    a.degreeOf i ≤ U * width p m n i ∧ b.degreeOf i ≤ U * width p m n i :=
  ⟨h.1.to_width hm hn hU le_rfl i, h.2.1.to_width hm hn le_rfl le_rfl i⟩

/-- Removing the forced power does not increase any individual degree.
Choose the zero quotient explicitly when the second representative vanishes. -/
theorem quotient (hm : 0 < m) (hn : 0 < n) (h : Paired p m n D U a b) :
    ∃ L : Jet K, b = q₁ p m ^(D+382) * L ∧
      ∀ i, L.degreeOf i ≤ U * width p m n i := by
  by_cases hb : b = 0
  · exact ⟨0, by simp [hb], by simp⟩
  obtain ⟨L,hL⟩ := h.2.2.1
  refine ⟨L,hL,?_⟩
  intro i
  have hd := h.2.1.to_width hm hn le_rfl le_rfl i
  rw [hL] at hb hd
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)] at hd
  exact (Nat.le_add_left _ _).trans hd

theorem center_equal (h : Paired p m n D U a b) {R : Type} [CommRing R] [CharP R p]
    (φ : K →+* R) (c : Center g m) (d : Center g n) :
    centerMap p φ c d 0 a = centerMap p φ c d 0 b := by
  apply h.2.2.2
  exact centerMap_onGraph _ c d _ (Ideal.bot_pow (Fact.out : p.Prime).ne_zero)
    (fun i => by simp)

theorem center_nonzero (h : Paired p m n D U a b) {R : Type} [CommRing R] [CharP R p]
    {φ : K →+* R} {c : Center g m} {d : Center g n}
    (ha : centerMap p φ c d 0 a ≠ 0) {L : Jet K} (hL : b = q₁ p m ^(D+382) * L) :
    centerMap p φ c d 0 b ≠ 0 ∧ centerMap p φ c d 0 L ≠ 0 := by
  rw [h.center_equal φ c d] at ha
  refine ⟨ha, ?_⟩
  rw [hL, map_mul] at ha
  exact right_ne_zero_of_mul ha

/-- The same quotient works at all centers and all compatible evaluations. -/
theorem quotient_nonzero (hm : 0 < m) (hn : 0 < n) (h : Paired p m n D U a b) :
    ∃ L : Jet K, b = q₁ p m ^(D+382) * L ∧
      (∀ i, L.degreeOf i ≤ U * width p m n i) ∧
      ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), OnGraph p m n ψ →
        ψ a ≠ 0 → ψ b ≠ 0 ∧ ψ L ≠ 0 := by
  obtain ⟨L,hL,hd⟩ := h.quotient hm hn
  refine ⟨L,hL,hd,?_⟩
  intro R _ _ ψ hψ ha
  rw [h.2.2.2 ψ hψ] at ha
  refine ⟨ha, ?_⟩
  rw [hL, map_mul] at ha
  exact right_ne_zero_of_mul ha

end Paired

end Singmaster.Pair
