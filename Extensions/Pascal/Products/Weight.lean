module

public import Pascal.Products.Families
public import Pascal.Majority.Main

/-!
# Ordinary row weights

A common integer scale clears the denominators of the four weights.
The support of each ordinary selector fits both repeated blocks.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial Singmaster.Majority

variable {x y J M N e d scale : ℕ} {θ : Fin 4 → ℕ} {s : Exp4}

def WeightedRow (θ : Fin 4 → ℕ) (d : ℕ) (s : Exp4) : Prop :=
  s.sum (fun j n => θ j * n) ≤ d

theorem weightedRow_iff : WeightedRow θ d s ↔
    θ 0 * s 0 + θ 1 * s 1 + θ 2 * s 2 + θ 3 * s 3 ≤ d := by
  rw [WeightedRow, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four]

/-- A common scale for weights 1/M, 1/N, 1/e, 1/e. -/
def scale4 (M N e : ℕ) : ℕ := M * N * e

def weights4 (M N e : ℕ) : Fin 4 → ℕ := ![N * e, M * e, M * N, M * N]

structure Fits (θ : Fin 4 → ℕ) (scale x y : ℕ) : Prop where
  first : θ 0 * x ≤ scale
  second : θ 1 * y ≤ scale
  third : θ 2 ≤ scale
  fourth : θ 3 ≤ scale

theorem weights4_fits (hx : x ≤ M) (hy : y ≤ N) (he : 0 < e) :
    Fits (weights4 M N e) (scale4 M N e) x y := by
  have h : M * N ≤ M * N * e := Nat.le_mul_of_pos_right _ he
  refine ⟨?_, ?_, h, h⟩
  · change N * e * x ≤ M * N * e
    exact (Nat.mul_le_mul_left _ hx).trans_eq (by ac_rfl)
  · change M * e * y ≤ M * N * e
    exact (Nat.mul_le_mul_left _ hy).trans_eq (by ac_rfl)

theorem weights4_pos (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (j : Fin 4) :
    0 < weights4 M N e j := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · exact Nat.mul_pos hN he
  · exact Nat.mul_pos hM he
  · exact Nat.mul_pos hM hN
  · exact Nat.mul_pos hM hN

theorem Row.weight (h : Row x y J s) (hf : Fits θ scale x y) :
    WeightedRow θ (3 * (J+1) * scale) s := by
  have h₀ := Nat.mul_le_mul_left (θ 0) h.1.le
  have h₁ := Nat.mul_le_mul_left (θ 1) h.2.1.le
  rw [← Nat.mul_assoc] at h₀ h₁
  have hx := h₀.trans (Nat.mul_le_mul_right _ hf.first)
  have hy := h₁.trans (Nat.mul_le_mul_right _ hf.second)
  have hz := Nat.add_le_add (Nat.mul_le_mul_right (s 2) hf.third)
    (Nat.mul_le_mul_right (s 3) hf.fourth)
  rw [← Nat.mul_add] at hz
  have huv := hz.trans (Nat.mul_le_mul_left _ h.2.2)
  rw [weightedRow_iff]
  linarith only [hx, hy, huv, Nat.zero_le scale]

theorem WeightedRow.mono (h : WeightedRow θ d s) {d' : ℕ} (hd : d ≤ d') :
    WeightedRow θ d' s :=
  le_trans h hd

theorem weighted_of_support {K : Type*} [CommRing K] {F : MvPolynomial (Fin 4) K}
    (h : ∀ s ∈ F.support, Row x y J s) (hf : Fits θ scale x y) :
    Weighted θ (3 * (J+1) * scale) F :=
  fun s hs => (h s hs).weight hf

theorem weightedRows_finite (hθ : ∀ j, 0 < θ j) (d : ℕ) :
    {s : Exp4 | WeightedRow θ d s}.Finite := by
  apply (Finsupp.finite_of_degree_le d).subset
  intro s hs
  change s.degree ≤ d
  rw [degree_four]
  exact (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_mul_of_pos_left _ (hθ 0)) (Nat.le_mul_of_pos_left _ (hθ 1)))
    (Nat.le_mul_of_pos_left _ (hθ 2))) (Nat.le_mul_of_pos_left _ (hθ 3))).trans
    (weightedRow_iff.mp hs)

theorem rows_finite (x y J : ℕ) : {s : Exp4 | Row x y J s}.Finite := by
  apply (Finsupp.finite_of_degree_le (x*(J+1) + y*(J+1) + J)).subset
  intro s hs
  obtain ⟨h₀, h₁, h₂⟩ := hs
  change s.degree ≤ _
  rw [degree_four]
  omega

noncomputable instance rowFintype (x y J : ℕ) : Fintype (Subtype (Row x y J)) :=
  (rows_finite x y J).fintype

section Repeated

variable {L k t C D : ℕ}

theorem selector_le_firstCut (b : Budget L k t J C D) (scale : ℕ) :
    3 * (J+1) * scale ≤ firstCut L t D scale := by
  rw [firstCut, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have hu : 2 * (3 * (J+1)) + L*t ≤ 2 * D * (L*t) := by have := b.low; omega
  have hd := Nat.sub_add_cancel (show 1 ≤ 2 * D by have := b.divisor; omega)
  have he := congrArg (fun n => n * (L*t) * scale) hd
  linarith only [Nat.mul_le_mul_right scale hu, he]

theorem selector_le_secondCut (b : Budget L k t J C D) (scale : ℕ) :
    3 * (J+1) * scale ≤ (C+2) * (L*t) * scale :=
  Nat.mul_le_mul_right scale (by have := b.high; omega)

theorem Grid.repeated_ranks {A B K : Type*} [Field K] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (g : Grid A B K)
    (hx : Function.Injective g.x) (hy : Function.Injective g.y)
    (hne : ∀ a, P M (g.x a) ≠ 0)
    (hf : Fits θ scale (Fintype.card A) (Fintype.card B)) (b : Budget L k t J C D) :
    g.Ranks M (exponent L k t J D) J
      (WeightedRow θ (firstCut L t D scale)) (WeightedRow θ ((C+2) * (L*t) * scale)) :=
  g.ranks hx hy hne
    (fun _ hs => (hs.weight hf).mono (selector_le_firstCut b _))
    (fun _ hs => (hs.weight hf).mono (selector_le_secondCut b _))

end Repeated

end Singmaster.Products
