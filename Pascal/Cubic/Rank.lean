module

public import Pascal.Cubic.Products

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Submodule Module

theorem scaled_li {z w x : Vec} (hd : (evalM (cols z w)).det ≠ 0) (hx : ∀ i, x i ≠ 0)
    (k : ℕ) : LinearIndependent ℝ (fun j => x^k * cols z w j) := by
  let F : Vec →ₗ[ℝ] Vec := LinearMap.mul ℝ Vec (x^k)
  have hinj : Function.Injective F := by
    intro a b he
    funext i
    exact mul_left_cancel₀ (pow_ne_zero k (hx i)) (congrFun he i)
  have hli : LinearIndependent ℝ (cols z w) := linearIndependent_cols_of_det_ne_zero hd
  exact hli.map' F (LinearMap.ker_eq_bot.mpr hinj)

theorem rank_bound {n : ℕ} {v : Fin n → Vec} {A : Set Vec} (h : LinearIndependent ℝ v)
    (hs : ∀ i, v i ∈ span ℝ A) : n ≤ finrank ℝ (span ℝ A) := by
  have hh : span ℝ (Set.range v) ≤ span ℝ A := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hs i
  have h' := Submodule.finrank_mono hh
  rwa [finrank_span_eq_card h, Fintype.card_fin] at h'

theorem next_cubic {x y : Vec} (h : 8 ≤ finrank ℝ (span ℝ (upto x y))) {n : ℕ}
    (F : Fin n → Vec) (hn : n < 8)
    (hq : Set.range (quad x y) ⊆ Set.range F) :
    ∃ u ∈ deg3 x y, u ∉ span ℝ (Set.range F) := by
  by_contra! hs
  have hle : span ℝ (upto x y) ≤ span ℝ (Set.range F) := by
    apply span_le.mpr
    intro z hz
    rcases hz with hz|hz
    · exact subset_span (hq hz)
    · exact hs z hz
  have h' := (h.trans (Submodule.finrank_mono hle)).trans (finrank_range_le_card F)
  rw [Fintype.card_fin] at h'
  exact hn.not_ge h'

theorem select_pair {x y z w : Vec} (hd : (evalM (cols z w)).det ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hy : x*z ∈ span ℝ (line x y)) (hw : x*w ∈ span ℝ (line x y)) :
    ∃ u ∈ deg3 x y, ∃ v ∈ deg3 x y, (evalM (pair x y u v)).det ≠ 0 := by
  have hq := rank_bound ((scaled_li hd hx 2).comp subcols subcols_inj) (scaled_quad hy hw)
  have hu := rank_bound (scaled_li hd hx 3) (scaled_cubic hy hw)
  have hl : LinearIndependent ℝ (quad x y) :=
    linearIndependent_iff_card_le_finrank_span.mpr (by rw [Fintype.card_fin]; exact hq)
  obtain ⟨u,hu',hu''⟩ := next_cubic hu (quad x y) (by decide) (Set.Subset.refl _)
  let F : Fin 7 → Vec := Fin.cons u (quad x y)
  have hF : Set.range (quad x y) ⊆ Set.range F := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ, by simp [F]⟩
  obtain ⟨v,hv',hv''⟩ := next_cubic hu F (by decide) hF
  refine ⟨u,hu',v,hv',?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit]
  exact (hl.finCons hu'').finCons hv''

end Singmaster.Cubic


