import Results.SparseTail
import Results.Geometry
import Pascal.MixedDecoder.Classification

/-!
# Selection and the two rigidity theorems
-/

namespace Singmaster.MixedDecoder

theorem parameters : Parameters := by
  intro C D e hD he
  obtain ⟨g,τ,hτ,hτ',choose⟩ := Prices.selectWide 1 C hD he
  refine ⟨g,τ,hτ,hτ',?_⟩
  intro W K hW
  obtain ⟨σ,j,hD,hC,he,hq,hf,hT⟩ := choose W K hW
  refine ⟨σ,j,hD,hC,he,hq,?_,?_,?_,hT⟩
  · omega
  · exact Nat.le_trans (by omega : 7*σ.a ≤ 8*σ.a+2) (le_max_left _ _)
  · exact Nat.le_trans (by omega : 6*σ.e ≤ 8*σ.e+2) (le_max_right _ _)

theorem bound : Bound :=
  exclusion parameters Growing.verified graded_extension

end Singmaster.MixedDecoder

namespace Singmaster.Directions

theorem short_displacements : ∃ A T : ℕ, 0 < A ∧ Short A T :=
  short MixedDecoder.bound three_directions

theorem interior_rigidity : InteriorRigidity :=
  rigidity MixedDecoder.bound three_directions

end Singmaster.Directions
