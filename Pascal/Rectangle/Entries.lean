module

public import Pascal.Rectangle.Endpoints

/-!
# Nonzero ordinary entries at every tag

Projecting to constant interpolation rows recovers each probe column.
This gives nonzero integer entries on every tag of either arithmetic
system, independently of the transport.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products Majority

variable {Λ L U : Type*} {J : ℕ}

theorem project_constant (z : Λ → Fin 4 → ℤ) {F : L → Poly ℤ}
    (T : U → Poly ℤ) {a : L} (ha : F a = 1) (i : Λ × Jet J) (s : U) :
    integral z F T J i.1 i.2 a a a s = raw z T J i s := by
  simp only [integral, raw, ha, one_mul]

theorem nonzero_of_rank (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ)
    (T : U → Poly ℤ) (hF : ∃ a, F a = 1)
    (hT : LinearIndependent ℚ (castMatrix ℚ (raw z T J))) (i : Λ × Jet J) :
    ∃ a s, integral z F T J i.1 i.2 a a a s ≠ 0 := by
  obtain ⟨a,ha⟩ := hF
  refine ⟨a,?_⟩
  by_contra! hz
  apply hT.ne_zero i
  funext s
  specialize hz s
  rw [project_constant z T ha i s] at hz
  simp [castMatrix, hz]

variable {x y M N e k u C D c a v t q L' : ℕ} {g f : Centers x y}

theorem rank_second {K : Type*} [Field K]
    (h : g.RankOver K M (exponent L' k u J D) J
      (firstRows M N e L' u D) (secondRows M N e L' u C)) :
    LinearIndependent K (castMatrix K (raw g.point (secondary M N e L' k u J C D) J)) := by
  rw [raw_secondary]
  exact h.second

theorem primary_at (h : OrdinaryShape x y M N e L' k u J C D c)
    (hg : OrdinaryTarget g M N e L' k u J C D a t) (i : Tag x y J) :
    ∃ r s, integral g.point (interpolation x y J) (primary M N e L' u C D)
      J i.1 i.2 r r r s ≠ 0 :=
  nonzero_of_rank _ _ _ h.one (rank_first hg.rank) i

theorem secondary_at (h : OrdinaryShape x y M N e L' k u J C D c)
    (hg : OrdinaryTarget g M N e L' k u J C D a t) (i : Tag x y J) :
    ∃ r s, integral g.point (interpolation x y J) (secondary M N e L' k u J C D)
      J i.1 i.2 r r r s ≠ 0 :=
  nonzero_of_rank _ _ _ h.one (rank_second hg.rank) i

theorem difference_at (h : OrdinaryShape x y M N e L' k u J C D c)
    (hg : OrdinaryTarget g M N e L' k u J C D a t) (i : Tag x y J) :
    ∃ r s, integral g.point (interpolation x y J) (difference M N e L' k u J C D)
      J i.1 i.2 r r r s ≠ 0 :=
  nonzero_of_rank _ _ _ h.one (rank_difference hg.rank) i

theorem helper_at (h : OrdinaryShape x y M N e L' k u J C D c)
    (hf : OrdinaryHelper g f M N e L' k u J C D v t q) (i : Tag x y J) :
    ∃ r s, integral f.point (interpolation x y J) (difference M N e L' k u J C D)
      J i.1 i.2 r r r s ≠ 0 :=
  nonzero_of_rank _ _ _ h.one (rank_difference hf.rank) i

end Singmaster.Rectangle
