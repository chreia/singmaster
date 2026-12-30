module

public import Pascal.Cuts.Outer

/-!
# Calculus for numerical cut dimensions

Intermediate coordinates can be concatenated over a finite set or tensored
over a family of factors. The outer argument sets require no finiteness.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

namespace RankLE

variable {K X Y X' Y' I : Type*} [Field K] {Z Z' : X → Y → K} {r s : ℕ}

theorem of_fintype [Fintype I] (B : X → I → K) (H : I → Y → K)
    (h : ∀ x y, Z x y = ∑ i, B x i * H i y) : RankLE Z (Fintype.card I) := by
  let e := Fintype.equivFin I
  refine ⟨fun x i => B x (e.symm i), fun i y => H (e.symm i) y, ?_⟩
  intro x y
  rw [h]
  exact Fintype.sum_equiv e _ _ (by intro i; simp)

theorem zero (r : ℕ) : RankLE (fun (_ : X) (_ : Y) => (0 : K)) r :=
  ⟨0, 0, by simp⟩

theorem rows (Z : X → Y → K) [Fintype X] : RankLE Z (Fintype.card X) := by
  classical
  exact of_fintype (fun x i => if x = i then 1 else 0) Z (by simp)

theorem congr (hz : RankLE Z r) (he : ∀ x y, Z x y = Z' x y) : RankLE Z' r := by
  rwa [← funext (fun x => funext (he x))]

theorem pull (hz : RankLE Z r) (f : X' → X) (g : Y' → Y) :
    RankLE (fun x y => Z (f x) (g y)) r := by
  obtain ⟨B,H,h⟩ := hz
  exact ⟨fun x => B (f x), fun i y => H i (g y), fun x y => h _ _⟩

theorem transpose (hz : RankLE Z r) : RankLE (fun y x => Z x y) r := by
  obtain ⟨B,H,h⟩ := hz
  exact ⟨fun y i => H i y, fun i x => B x i, fun y x => by simp [h,mul_comm]⟩

theorem add (hz : RankLE Z r) (hz' : RankLE Z' s) :
    RankLE (fun x y => Z x y + Z' x y) (r+s) := by
  obtain ⟨B,H,h⟩ := hz
  obtain ⟨C,U,hu⟩ := hz'
  rw [show r+s = Fintype.card (Fin r ⊕ Fin s) by simp]
  apply of_fintype (fun x => Sum.elim (B x) (C x)) (Sum.elim H U)
  intro x y
  simp [h, hu, Fintype.sum_sum_type]

theorem mono (hz : RankLE Z r) (hrs : r ≤ s) : RankLE Z s := by
  simpa [Nat.add_sub_of_le hrs] using hz.add (zero (s-r))

theorem mul (hz : RankLE Z r) (hz' : RankLE Z' s) :
    RankLE (fun x y => Z x y * Z' x y) (r*s) := by
  obtain ⟨B,H,h⟩ := hz
  obtain ⟨C,U,hu⟩ := hz'
  rw [show r*s = Fintype.card (Fin r × Fin s) by simp]
  apply of_fintype (fun x p => B x p.1 * C x p.2) (fun p y => H p.1 y * U p.2 y)
  intro x y
  simp only [h, hu, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sum [Fintype I] {A : I → X → Y → K} {k : I → ℕ}
    (h : ∀ i, RankLE (A i) (k i)) :
    RankLE (fun x y => ∑ i, A i x y) (∑ i, k i) := by
  choose B H hz using h
  rw [show ∑ i, k i = Fintype.card (Σ i, Fin (k i)) by simp [Fintype.card_sigma]]
  apply of_fintype (fun x p => B p.1 x p.2) (fun p y => H p.1 p.2 y)
  intro x y
  simp only [hz, Fintype.sum_sigma]

theorem tagged [Fintype I] {A : I → X → Y → K} {k : I → ℕ}
    (h : ∀ i, RankLE (A i) (k i)) :
    RankLE (fun x (y : I × Y) => A y.1 x y.2) (∑ i, k i) := by
  classical
  choose B H hz using h
  rw [show ∑ i, k i = Fintype.card (Σ i, Fin (k i)) by simp [Fintype.card_sigma]]
  apply of_fintype (fun x p => B p.1 x p.2)
    (fun p y => if y.1 = p.1 then H p.1 p.2 y.2 else 0)
  intro x y
  rw [Fintype.sum_sigma, Finset.sum_eq_single y.1]
  · simp [hz]
  · exact fun i _ hi => by simp [Ne.symm hi]
  · simp

theorem prod [Fintype I] {A : I → X → Y → K} {k : I → ℕ}
    (h : ∀ i, RankLE (A i) (k i)) :
    RankLE (fun x y => ∏ i, A i x y) (∏ i, k i) := by
  classical
  choose B H hz using h
  rw [show ∏ i, k i = Fintype.card ((i : I) → Fin (k i)) by simp [Fintype.card_pi]]
  apply of_fintype (fun x p => ∏ i, B i x (p i)) (fun p y => ∏ i, H i (p i) y)
  intro x y
  simp only [hz, Fintype.prod_sum, Finset.prod_mul_distrib]


theorem cols (Z : X → Y → K) [Fintype Y] : RankLE Z (Fintype.card Y) :=
  (rows (fun y x => Z x y)).transpose

theorem scale_cols (hz : RankLE Z r) (k : Y → K) :
    RankLE (fun x y => k y * Z x y) r := by
  obtain ⟨B,H,h⟩ := hz
  refine ⟨B, fun i y => k y * H i y, fun x y => ?_⟩
  simp only [h, Finset.mul_sum, mul_left_comm]

theorem sum_cols [Fintype I] (hz : RankLE Z r) (a : Y' → I → Y) :
    RankLE (fun x y => ∑ i, Z x (a y i)) r := by
  obtain ⟨B,H,h⟩ := hz
  refine ⟨B, fun j y => ∑ i, H j (a y i), fun x y => ?_⟩
  simp only [h, Finset.mul_sum]
  exact Finset.sum_comm

theorem columns [Fintype I] (B : X → I → K) (H : I → Y → K) :
    RankLE (fun x y => ∑ i, B x i * H i y) (Fintype.card I) :=
  of_fintype B H (by intros; rfl)

end RankLE

end Singmaster.Cuts

