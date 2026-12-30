module

public import Pascal.Affine.Division

/-!
# A bounded representative nonvanishing at every target

The required input to family reduction is always a pure power of
the polynomial on the first axis.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial
open Singmaster.Grid (atPoint)

variable {K : Type*} [Field K] {ι τ : Type*} {m n a b d : ℕ}
  {T : Finset τ} {φ : τ → K × K} {F : ι → Poly K}

def gridIdeal (m n d : ℕ) (F : ι → Poly K) : Ideal (Poly K) :=
  Ideal.span (insert (axis K 0 m d) (insert (axis K 1 n d) (Set.range F)))

theorem mem_grid₀ : axis K 0 m d ∈ gridIdeal m n d F :=
  Ideal.subset_span (by simp)

theorem mem_grid₁ : axis K 1 n d ∈ gridIdeal m n d F :=
  Ideal.subset_span (by simp)

theorem mem_grid_eq (i : ι) : F i ∈ gridIdeal m n d F :=
  Ideal.subset_span (by simp [Set.mem_range])

theorem degree_factor {f g : Poly K} (h : f ∣ g) (hg : g ≠ 0) (i : Fin 2) :
    f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨q, rfl⟩ := h
  rcases mul_ne_zero_iff.mp hg with ⟨hf, hq⟩
  rw [degreeOf_mul_eq hf hq]
  exact Nat.le_add_right _ _

theorem target_candidate [Fintype K] [Fintype ι]
    (h₀ : ∃ i, F i ≠ 0) (hsep : separated m n T φ F)
    (hdeg : ∀ i, (F i).degreeOf 0 ≤ a ∧ (F i).degreeOf 1 ≤ b)
    (hcard : 2*a*b+2*a+2*b < Fintype.card K)
    (hT : T.card < Fintype.card K)
    (hgood : good T φ (axis K 0 m d)) :
    ∃ A ∈ rect K 0 1 a (2*b), A ∈ gridIdeal m n d F ∧ good T φ A := by
  classical
  obtain ⟨U, V, B, hF, hU, hV, hB⟩ := split_factors h₀ hsep
  obtain ⟨i₀, hi₀⟩ := h₀
  have hne : U*V*B i₀ ≠ 0 := by rwa [← hF]
  have hne₁ := (mul_ne_zero_iff.mp hne).1
  have hne₂ := (mul_ne_zero_iff.mp hne).2
  have hUB (i : ι) : U * B i ∈ gridIdeal m n d F := by
    apply cancel_grid hV mem_grid₀ mem_grid₁
    rw [← mul_assoc, mul_comm V, ← hF i]
    exact mem_grid_eq i
  have hdu : U.degreeOf 0 ≤ a ∧ U.degreeOf 1 ≤ b := by
    have hd : U ∣ F i₀ := by rw [hF, mul_assoc]; exact dvd_mul_right _ _
    exact ⟨(degree_factor hd hi₀ _).trans (hdeg i₀).1,
      (degree_factor hd hi₀ _).trans (hdeg i₀).2⟩
  have hdb (i : ι) :
      (B i).degreeOf 0 ≤ a - U.degreeOf 0 ∧ (B i).degreeOf 1 ≤ b - U.degreeOf 1 := by
    by_cases hz : B i = 0
    · simp [hz]
    have hd := hdeg i
    obtain ⟨hneU, hneV⟩ := mul_ne_zero_iff.mp hne₁
    rw [hF, degreeOf_mul_eq hne₁ hz, degreeOf_mul_eq hneU hneV, degreeOf_mul_eq hne₁ hz,
      degreeOf_mul_eq hneU hneV] at hd
    omega
  obtain ⟨R, hr₀, hr₁, hr⟩ :=
    family_representative B ⟨i₀, hne₂⟩ hB hdb (by omega) (axis K 0 m d)
      (axis_degree (by decide : (0 : Fin 2) ≠ 1) m d).2
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
  have hUR : U*R ∈ gridIdeal m n d F := by
    have hh : U*(axis K 0 m d - R) ∈ gridIdeal m n d F := by
      rw [← hc, Finset.mul_sum]
      apply Ideal.sum_mem
      intro i _
      rw [mul_left_comm]
      exact (gridIdeal m n d F).mul_mem_left _ (hUB i)
    rw [mul_sub] at hh
    have ht := (gridIdeal m n d F).sub_mem
      ((gridIdeal m n d F).mul_mem_left U (mem_grid₀ (m := m) (d := d))) hh
    rwa [sub_sub_cancel] at ht
  have hbounds (q : Poly K) (hx : q.degreeOf 0 ≤ a - U.degreeOf 0) (hy : q.degreeOf 1 ≤ 2*(b - U.degreeOf 1)) :
      U*q ∈ rect K 0 1 a (2*b) :=
    ⟨(degreeOf_mul_le _ _ _).trans (by omega), (degreeOf_mul_le _ _ _).trans (by omega)⟩
  let J (t : τ) := RingHom.ker (atPoint (φ t).1 (φ t).2)
  apply avoid_ideals (gridIdeal m n d F) J T hT
  intro t ht
  let ev := atPoint (φ t).1 (φ t).2
  by_cases he : ∀ i, ev (B i) = 0
  · refine ⟨U*R, hbounds _ hr₀ hr₁, hUR, ?_⟩
    change ev (U*R) ≠ 0
    have hh := congrArg ev hc
    rw [map_sum, map_sub] at hh
    have hz : (∑ i : ι, ev (c i * B i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [map_mul, he, mul_zero]
    rw [hz] at hh
    rw [map_mul, ← sub_eq_zero.mp hh.symm]
    exact mul_ne_zero (hU t ht) (hgood t ht)
  · push Not at he
    obtain ⟨i, hi⟩ := he
    have hd := hdb i
    refine ⟨U*B i, hbounds _ (by omega) (by omega), hUB i, ?_⟩
    change ev (U*B i) ≠ 0
    rw [map_mul]
    exact mul_ne_zero (hU t ht) hi

end Singmaster.Affine
end
