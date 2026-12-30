module

public import Schedule.WidthBridge

/-!
# A uniform strip for sparse positions

The explicit schedule also gives a single exponent for the comparison of
two positions, independently of the common entry.
-/

@[expose] public section

namespace Singmaster.Numerals.Setup

open Products Final Decoder Effective Contact.Elimination Pair Prices

private theorem strips {D U B : ℕ} (hd : 6*contactBudget+6 ≤ D)
    (hu : totalBudget contactBudget D ≤ U) (hb : (parameters D U).cutoff ≤ B) :
    5 ≤ B ∧ ∀ {t n N k m : ℕ}, Left t n k → Left t N m →
      B ≤ k → k < m → k ^ B < n → m ^ B < N → ∃ v, NearLine B m n N v := by
  obtain ⟨W,K,hW,hw,hk,hbad⟩ := schedule verified_width D U
  have hc : 4*totalBudget contactBudget D + 2*(D+382) + 8 ≤ channel D U :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _) _
  have he : 2*totalBudget contactBudget D ≤ 2*U+1 :=
    (Nat.mul_le_mul_left _ hu).trans (Nat.le_succ _)
  have hcomp : Compatible (parameters D U).make D (totalBudget contactBudget D) := ⟨rfl,hc,he⟩
  simp only [cutoff,nativeFloor,max_le_iff] at hb
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hb
  have hlarge := Nat.le_trans (by decide : 5 ≤ 1000) h₀
  exact ⟨hlarge, fun h h' => lines hcomp (known_windows h₀ h₁ hd)
    ((parameters D U).tune hW hw hk) hbad
    ⟨hlarge,h₂,h₃,fun _ hh => ready_native (h₄.trans hh),h₅,h₆⟩ h h'⟩

theorem sparse : SparseLines :=
  ⟨exponent, strips (D := firstD) (U := firstU) le_rfl le_rfl (cutoff_le firstD firstU)⟩

end Singmaster.Numerals.Setup

#print axioms Singmaster.Numerals.Setup.sparse
