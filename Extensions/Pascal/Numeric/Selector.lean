module

public import Pascal.Numeric.Window
public import Mathlib.Data.Fintype.Prod

/-!
# Choosing an interval by rounding the forbidden logarithmic scales

Every forbidden interval rules out at most one point of a fixed grid.
There are fewer than 4500 C such intervals for six entries.
-/

@[expose] public section
noncomputable section

namespace Singmaster.Numeric.Selector
open Real Finset

def reject (z a : ℝ) (j : ℕ) : ℕ := ⌊a / (j*z) + 1/2⌋₊

theorem apart {z a : ℝ} {i j : ℕ} (hz : 0 < z) (hi : 0 < i) (hj : 1 ≤ j)
    (h : reject z a j ≠ i) : z/2 ≤ |a - (j:ℝ) * ((i:ℝ)*z)| := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hp : 0 < (j:ℝ)*z := mul_pos (by linarith) hz
  have hl : z ≤ (j:ℝ)*z := le_mul_of_one_le_left hz.le hj'
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hh
  apply h
  apply (Nat.floor_eq_iff' hi.ne').mpr
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hp]
    linarith
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hp]
    linarith

structure Avoids (z : ℝ) (i C : ℕ) (u : Fin 6 → ℕ) : Prop where
  size : ∀ v (j : ℕ), 1 ≤ j → j ≤ J C →
    z/2 ≤ |log (u v) - (j:ℝ) * ((i:ℝ)*z)|
  gap : ∀ v w,
    z/2 ≤ |log |(u v:ℝ) - u w| - (i:ℝ)*z|
  ratio : ∀ v w (j : ℕ), 2 ≤ j → j ≤ J C →
    z/2 ≤ |(log (u v) - log (u w)) - ((j:ℝ)-1) * ((i:ℝ)*z)|

theorem choose {z : ℝ} {C : ℕ} (hz : 0 < z) (hc : 1 ≤ C) (u : Fin 6 → ℕ) :
    ∃ i ∈ Icc (4500*C) (9000*C), Avoids z i C u := by
  let A := univ.image fun t : Fin 6 × Fin (J C) =>
    reject z (log (u t.1)) (t.2.val+1)
  let B := univ.image fun t : Fin 6 × Fin 6 =>
    reject z (log |(u t.1:ℝ) - u t.2|) 1
  let F := univ.image fun t : Fin 6 × Fin 6 × Fin (J C) =>
    reject z (log (u t.1) - log (u t.2.1)) (t.2.2.val+1)
  have ha : A.card ≤ 6 * J C := by
    apply card_image_le.trans
    simp
  have hb : B.card ≤ 36 := by
    apply card_image_le.trans
    simp
  have hf : F.card ≤ 6 * (6 * J C) := by
    apply card_image_le.trans
    simp
  have hcard : (A ∪ B ∪ F).card < (Icc (4500*C) (9000*C)).card := by
    have h₁ := card_union_le A B
    have h₂ := card_union_le (A ∪ B) F
    rw [Nat.card_Icc]
    unfold J at ha hf
    omega
  obtain ⟨i,hi,h⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨i,hi,?_⟩
  have hpos : 0 < i := by have := (mem_Icc.mp hi).1; omega
  constructor
  · intro v j hj hj'
    apply apart hz hpos hj
    intro he
    apply h
    refine mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨(v,⟨j-1, by omega⟩),mem_univ _,?_⟩))
    change reject z _ (j-1+1) = i
    rwa [Nat.sub_add_cancel hj]
  · intro v w
    rw [← one_mul ((i:ℝ)*z), ← Nat.cast_one (R:=ℝ)]
    refine apart hz hpos (by decide) (fun he => h ?_)
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(v,w),mem_univ _,he⟩))
  · intro v w j hj hj'
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub (show 1 ≤ j by omega)]
    apply apart hz hpos (by omega)
    intro he
    apply h
    refine mem_union_right _ (mem_image.mpr ⟨(v,w,⟨j-2,by omega⟩),mem_univ _,?_⟩)
    change reject z _ (j-2+1) = i
    rwa [show j-2+1 = j-1 by omega]

end Singmaster.Numeric.Selector
