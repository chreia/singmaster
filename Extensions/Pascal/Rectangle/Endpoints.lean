module

public import Pascal.Rectangle.Dimension

/-!
# Ordinary endpoint maps on the arithmetic data

All helpers share the degree box and local ordinary row families.
The rank assertions come directly from the integral columns of the
target and helper systems after casting to the rational numbers.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open MvPolynomial Products Majority

variable {K Λ : Type*} [Field K] {x y M N e L k u J C D c a v t q : ℕ}
  {g f : Centers x y}

theorem rank_base (h : g.RankOver K M (exponent L k u J D) J
    (firstRows M N e L u D) (secondRows M N e L u C)) :
    LinearIndependent K (castMatrix K (raw g.point (interpolation x y J) J)) := by
  rw [raw_interpolation]
  have hr := h.interpolation
  rwa [Fintype.card_fin, Fintype.card_fin] at hr

theorem rank_first (h : g.RankOver K M (exponent L k u J D) J
    (firstRows M N e L u D) (secondRows M N e L u C)) :
    LinearIndependent K (castMatrix K (raw g.point (primary M N e L u C D) J)) := by
  rw [raw_primary]
  exact h.first

theorem rank_difference (h : g.RankOver K M (exponent L k u J D) J
    (firstRows M N e L u D) (secondRows M N e L u C)) :
    LinearIndependent K (castMatrix K (raw g.point (difference M N e L k u J C D) J)) := by
  rw [raw_difference]
  exact h.difference

theorem degree_difference (h : OrdinaryShape x y M N e L k u J C D c)
    (s : Probe M N e L u C D) (j : Fin 4) :
    (difference M N e L k u J C D s).degreeOf j ≤ degrees M N e L u C D j :=
  (degreeOf_sub_le j _ _).trans (max_le (h.degreeS₁ s j) (h.degreeS₂ s j))

theorem target_upper (h : OrdinaryShape x y M N e L k u J C D c) (z : Λ → Fin 4 → ℤ) :
    Nonempty (Decomposition
      (actual ℚ z (interpolation x y J) (primary M N e L u C D) J)
      (diagBox M N e L u C D)) :=
  actual_upper z _ _ J (degrees M N e L u C D) h.degreeE h.degreeS₁

theorem helper_upper (h : OrdinaryShape x y M N e L k u J C D c) (z : Λ → Fin 4 → ℤ) :
    Nonempty (Decomposition
      (actual ℚ z (interpolation x y J) (difference M N e L k u J C D) J)
      (diagBox M N e L u C D)) :=
  actual_upper z _ _ J (degrees M N e L u C D) h.degreeE (degree_difference h)

def cutSize (M N e L u C D : ℕ) := ∏ j, (2 * degrees M N e L u C D j + 1)

theorem target_slices (K : Type*) [Field K] (h : OrdinaryShape x y M N e L k u J C D c)
    (z : Λ → Fin 4 → ℤ) :
    Cuts.Slices (actual K z (interpolation x y J) (primary M N e L u C D) J)
      (cutSize M N e L u C D) (cutSize M N e L u C D) (Fintype.card (Jet J)) :=
  actual_slices K z _ _ J (degrees M N e L u C D) h.degreeE h.degreeS₁

theorem helper_slices (K : Type*) [Field K] (h : OrdinaryShape x y M N e L k u J C D c)
    (z : Λ → Fin 4 → ℤ) :
    Cuts.Slices (actual K z (interpolation x y J) (difference M N e L k u J C D) J)
      (cutSize M N e L u C D) (cutSize M N e L u C D) (Fintype.card (Jet J)) :=
  actual_slices K z _ _ J (degrees M N e L u C D) h.degreeE (degree_difference h)

theorem ideal_lower (h : OrdinaryTarget g M N e L k u J C D a t) :
    Nonempty (Readable (ideal ℚ g.point (interpolation x y J) J) (Jet (J/4))) := by
  rw [ideal_convolution]
  have hr := rank_base h.rank
  exact ideal_readable hr hr hr

theorem target_lower [Fintype (Probe M N e L u C D)] (h : OrdinaryTarget g M N e L k u J C D a t) :
    Nonempty (Readable
      (actual ℚ g.point (interpolation x y J) (primary M N e L u C D) J)
      (Jet (J/4))) := by
  rw [actual_convolution]
  have hr := rank_base h.rank
  exact readable_of_independent hr hr hr (rank_first h.rank)

theorem helper_lower [Fintype (Probe M N e L u C D)] (h : OrdinaryHelper g f M N e L k u J C D v t q) :
    Nonempty (Readable
      (actual ℚ f.point (interpolation x y J) (difference M N e L k u J C D) J)
      (Jet (J/4))) := by
  rw [actual_convolution]
  have hr := rank_base h.rank
  exact readable_of_independent hr hr hr (rank_difference h.rank)

end Singmaster.Rectangle

