module

public import Pascal.Products.Columns

/-!
# Ordinary matrix blocks in four coordinates

Each block has its own row set. Restricting the difference to the first
set recovers the first block, which already has independent columns.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial

section Disjoint

variable {I L R K : Type*} [Field K]

theorem left_independent {f : I → L → K} (h : LinearIndependent K f) (R : Type*) :
    LinearIndependent K (fun i => Sum.elim (f i) (0 : R → K)) :=
  LinearIndependent.of_comp (LinearMap.funLeft K K Sum.inl) h

theorem right_independent {f : I → R → K} (h : LinearIndependent K f) (L : Type*) :
    LinearIndependent K (fun i => Sum.elim (0 : L → K) (f i)) :=
  LinearIndependent.of_comp (LinearMap.funLeft K K Sum.inr) h

theorem difference_independent {f : I → L → K} (h : LinearIndependent K f)
    (g : I → R → K) :
    LinearIndependent K
      (fun i => Sum.elim (f i) (0 : R → K) - Sum.elim (0 : L → K) (g i)) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft K K Sum.inl)
  have he : (LinearMap.funLeft K K Sum.inl) ∘
      (fun i => Sum.elim (f i) (0 : R → K) - Sum.elim (0 : L → K) (g i)) = f := by
    ext i j
    exact sub_zero _
  rwa [he]

end Disjoint

namespace Grid

variable {A B K : Type*} (g : Grid A B K) {J M k : ℕ} {r₁ r₂ : Exp4 → Prop}

/-- The first block has multiplier one. -/
noncomputable def S₁ [CommRing K] (J : ℕ) (r₁ r₂ : Exp4 → Prop) (i : (A × B) × Jet J) :
    Subtype r₁ ⊕ Subtype r₂ → K :=
  Sum.elim (g.columns J 1 r₁ i) 0

/-- The second block carries the indicated power of the first factorial. -/
noncomputable def S₂ [CommRing K] (M k J : ℕ) (r₁ r₂ : Exp4 → Prop)
    (i : (A × B) × Jet J) : Subtype r₁ ⊕ Subtype r₂ → K :=
  Sum.elim 0 (g.columns J (P M (X 0)^k) r₂ i)

variable [Field K] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- The simultaneous rank conclusions needed at a family of centers. -/
structure Ranks (M k J : ℕ) (r₁ r₂ : Exp4 → Prop) : Prop where
  interpolation : LinearIndependent K
    (g.columns J 1 (Row (Fintype.card A) (Fintype.card B) J))
  first : LinearIndependent K (g.S₁ J r₁ r₂)
  second : LinearIndependent K (g.S₂ M k J r₁ r₂)
  difference : LinearIndependent K (fun i => g.S₁ J r₁ r₂ i - g.S₂ M k J r₁ r₂ i)

theorem ranks (hx : Function.Injective g.x) (hy : Function.Injective g.y)
    (hne : ∀ a, P M (g.x a) ≠ 0)
    (h₁ : ∀ s, Row (Fintype.card A) (Fintype.card B) J s → r₁ s)
    (h₂ : ∀ s, Row (Fintype.card A) (Fintype.card B) J s → r₂ s) :
    g.Ranks M k J r₁ r₂ := by
  have hH : ∀ a, eval (g.point a) (P M (X 0)^k) ≠ 0 := by
    intro a
    rw [map_pow, map_P, eval_X]
    exact pow_ne_zero _ (hne a.1)
  have hfirst := g.columns_independent hx hy (H := 1) (by simp) h₁
  have hsecond := g.columns_independent hx hy hH h₂
  exact ⟨g.interpolation_independent hx hy J, left_independent hfirst _,
    right_independent hsecond _, difference_independent hfirst _⟩

end Grid

end Singmaster.Products
