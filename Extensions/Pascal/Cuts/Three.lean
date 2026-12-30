module

public import Pascal.Cuts.Rectangle

/-!
# All three cuts of the error rectangle

The first flattening has a charge for each pattern. Only patterns with
many individual errors require summing over centers. Neither of the
other two cut dimensions contains the pattern count.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

open Fintype

variable {K Λ J L P R S X I Y V σ A N : Type*} [Field K]

structure ThreeCuts (Z : Left X L I P → Middle Λ J Y → Right R V S → K)
    (r₁ r₂ r₃ : ℕ) : Prop where
  first_le : RankLE (first Z) r₁
  second_le : RankLE (second Z) r₂
  third_le : RankLE (third Z) r₃

namespace ThreeCuts

variable {Z : Left X L I P → Middle Λ J Y → Right R V S → K}
  {r₁ r₂ r₃ s₁ s₂ s₃ : ℕ}

theorem mono (h : ThreeCuts Z r₁ r₂ r₃) (h₁ : r₁ ≤ s₁) (h₂ : r₂ ≤ s₂) (h₃ : r₃ ≤ s₃) :
    ThreeCuts Z s₁ s₂ s₃ :=
  ⟨h.first_le.mono h₁, h.second_le.mono h₂, h.third_le.mono h₃⟩

theorem pad (h : ThreeCuts Z r₁ r₂ r₃) :
    ThreeCuts Z (max 1 r₁) (max 1 r₂) (max 1 r₃) :=
  h.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

theorem factors (h : ThreeCuts Z r₁ r₂ r₃) :
    ∃ (B : Left X L I P → Fin r₁ → K)
      (H : Fin r₁ → Middle Λ J Y → Fin r₂ → K)
      (C : Right R V S → Fin r₂ → K)
      (D : Bottom I P V S → Fin r₃ → K)
      (E : Fin r₃ → Top Λ X L J Y R → K),
      (∀ x m y, Z x m y = ∑ i, ∑ j, B x i * H i m j * C y j) ∧
      (∀ x m y, Z x m y = ∑ i, D (x.2,y.2) i * E i (m.1,x.1,m.2,y.1)) := by
  obtain ⟨B,H,C,h₁⟩ := RankLE.simultaneous (Z := Z) h.first_le h.second_le
  obtain ⟨D,E,h₂⟩ := h.third_le
  exact ⟨B,H,C,D,E,h₁,fun x m y => h₂ (x.2,y.2) (m.1,x.1,m.2,y.1)⟩

end ThreeCuts

variable [Fintype σ] [DecidableEq σ]

/-- q is the uncompressed channel input dimension. The common span g
and the center count times the local span l occupy separate branches. -/
def patternSize {t : ℕ} (q r s g l : ℕ) (p : Pattern σ t) : ℕ :=
  if t < 2 * count p.val true then
    g * (r ^ count p.val true * q ^ (card σ - count p.val true))
  else
    l * (s ^ count p.val false * q ^ (card σ - count p.val false))

def leftSize (σ : Type*) [Fintype σ] [DecidableEq σ] (t q r s g l : ℕ) : ℕ :=
  ∑ p : Pattern σ t, patternSize q r s g l p

variable {O : Features K Λ J L P R S} {g h k r s : ℕ} (o : Slices O g h k)
  {T : Bank K Λ σ X Y I V A N} (D : T.Repair r s)
  [Fintype Λ] [Fintype X] [Fintype I]

include o in
omit [DecidableEq σ] in
theorem first_pattern {t : ℕ} (p : Pattern σ t) :
    RankLE (first (rectangle O (D.term p.val)))
      (patternSize (card X * card I) r s g (card Λ * k) p) := by
  unfold patternSize
  split
  · exact o.first_common (D.all_common p.val)
  · rw [Nat.mul_assoc]
    exact o.first_individual (D.all_individual p.val)

include o D in
theorem first_error (t : ℕ) :
    RankLE (first (rectangle O (T.error t)))
      (leftSize σ t (card X * card I) r s g (card Λ * k)) := by
  apply (RankLE.sum (fun p : Pattern σ t => first_pattern o D p)).congr
  intro x q
  simp only [first, rectangle, D.expansion, Finset.mul_sum]

include o D in
theorem error_cuts [Fintype V] [Fintype A] [Fintype N] (t : ℕ) :
    ThreeCuts (rectangle O (T.error t))
      (leftSize σ t (card X * card I) r s g (card Λ * k))
      (h * card V ^ card σ) (card Λ * (k * (card A + card N) ^ card σ)) := by
  refine ⟨first_error o D t, ?_, o.third_cut (T.vertical t)⟩
  simpa only [Fintype.card_fun] using o.second_cut (T.error t)

end Singmaster.Cuts

