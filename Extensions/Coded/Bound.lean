module

public import Coded.Certificate
public import Wide.Growing.Exclusion
public import Columns.Tail

/-!
# The mixed-column result on the scheduled comparison
-/

@[expose] public section
namespace Singmaster.Growing

theorem fixed_wide_of_extension (h : ExtensionBound) : Affine.FixedWide := by
  intro k hk
  obtain ⟨M,C,hMC⟩ := verified.fixed h k hk
  exact ⟨M,C,fun _ _ _ _ x y _ hm hn => hMC x y hm hn⟩

end Singmaster.Growing
