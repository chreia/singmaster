module

public import Pascal.Numeric.BilinearPhase

/-!
# Correlations on the common support of two cofactors
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Bilinear

open Finset Real

variable {T : ℕ} {P V a b : ℝ} {j l u v w : ℕ}

def kernel (P a b : ℝ) (j l u v : ℕ) : ℂ :=
  if u*v ∈ band P then eC (phase P a b j l (u*v)) else 0

def corr (P V a b : ℝ) (j l v w : ℕ) : ℝ :=
  ‖∑ u ∈ Icc 1 ⌊4*(P/V)⌋₊, kernel P a b j l u v *
    (starRingEnd ℂ) (kernel P a b j l u w)‖

theorem cofactorBounds (hV : 0 < V) (hv : v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊) :
    V ≤ (v:ℝ) ∧ (v:ℝ) ≤ 2*V := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hv
  exact ⟨((Nat.floor_lt hV.le).mp h₁).le, (Nat.le_floor_iff (by positivity)).mp h₂⟩

theorem supportBounds (hp : 0 < P) (hV : 0 < V) (hv : v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊)
    (hu : u*v ∈ band P) : (P/V)/2 ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*(P/V) := by
  obtain ⟨hvl,hvr⟩ := cofactorBounds hV hv
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
  have hlo : P ≤ ((u*v:ℕ):ℝ) := ((Nat.floor_lt hp.le).mp h₁).le
  have hhi : ((u*v:ℕ):ℝ) ≤ 4*P := (Nat.le_floor_iff (by positivity)).mp h₂
  rw [Nat.cast_mul] at hlo hhi
  constructor
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), div_le_iff₀ hV]
    linarith [mul_le_mul_of_nonneg_left hvr (Nat.cast_nonneg (α := ℝ) u)]
  · rw [← mul_div_assoc, le_div_iff₀ hV]
    exact (mul_le_mul_of_nonneg_left hvl (Nat.cast_nonneg _)).trans hhi

theorem cardOuter {Y : ℝ} (hY : 0 ≤ Y) : ((Icc 1 ⌊4*Y⌋₊).card : ℝ) ≤ 4*Y := by
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

theorem cardCofactors (hV : 0 < V) :
    ((Ioc ⌊V⌋₊ ⌊2*V⌋₊).card : ℝ) ≤ 2*V := by
  rw [Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))

theorem corrTriv (hp : 0 < P) (hV : 0 < V) (a b : ℝ) (j l v w : ℕ) :
    corr P V a b j l v w ≤ 4 * (P/V) := by
  have h : ∀ u v, ‖kernel P a b j l u v‖ ≤ 1 := by
    intro u v
    rw [kernel]
    split <;> simp [norm_eC]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (cardOuter (by positivity : 0 ≤ P/V))
  calc
    _ ≤ ∑ _u ∈ Icc 1 ⌊4*(P/V)⌋₊, (1:ℝ) := by
      apply sum_le_sum
      intro u _
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h u w)).trans (h u v)
    _ = _ := by simp

theorem corrFar (s : Scale T P) (h : IntCancel T P)
    (hj : 1 ≤ j) (hl : 1 ≤ l) (htj : 1000*j ≤ T) (htl : 1000*l ≤ T)
    (ha : P ^ (4/(T:ℝ)) ≤ |a|) (ha' : |a| ≤ P ^ ((T:ℝ)/1000))
    (hb : |b| ≤ |a| * P ^ (-4/(T:ℝ)))
    (hV : 0 < V) (hY : P ^ (1/(5:ℝ)) ≤ P/V) (hY' : P/V ≤ P)
    (hv : v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊) (hw : w ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊)
    (hgap : V * P ^ (-1/(T:ℝ)) < |(v:ℝ) - w|) :
    corr P V a b j l v w ≤ (P/V) * P ^ (-sigma T) := by
  have hp := lt_trans zero_lt_one s.pos
  let E := (Icc 1 ⌊4*(P/V)⌋₊).filter (fun u : ℕ => u*v ∈ band P ∧ u*w ∈ band P)
  let f := phase (P/V) (a * deltaCoeff V j v w) (b * deltaCoeff V l v w) j l
  have hs : corr P V a b j l v w = ‖∑ u ∈ E, eC (f u)‖ := by
    unfold corr E
    rw [sum_filter]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    have hphase := subPhase P a b j l u v w hV
    by_cases h₁ : u*v ∈ band P <;> by_cases h₂ : u*w ∈ band P <;>
      simp [kernel, f, h₁, h₂, ← hphase, eC_sub]
  rw [hs]
  by_cases he : E.Nonempty
  · let i := E.min' he
    let k := E.max' he
    have hi := mem_filter.mp (E.min'_mem he)
    have hk := mem_filter.mp (E.max'_mem he)
    have hiY := (supportBounds hp hV hv hi.2.1).1
    have hkY := (supportBounds hp hV hv hk.2.1).2
    have heq : E = Icc i k := by
      refine Subset.antisymm (fun u hu => mem_Icc.mpr ⟨E.min'_le u hu, E.le_max' u hu⟩) ?_
      intro u hu
      obtain ⟨hui,huk⟩ := mem_Icc.mp hu
      have hmid (c : ℕ) (hi : i*c ∈ band P) (hk : k*c ∈ band P) : u*c ∈ band P :=
        mem_Ioc.mpr ⟨lt_of_lt_of_le (mem_Ioc.mp hi).1 (Nat.mul_le_mul_right c hui),
          (Nat.mul_le_mul_right c huk).trans (mem_Ioc.mp hk).2⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi.1).1.trans hui,
        huk.trans (mem_Icc.mp hk.1).2⟩, hmid v hi.2.1 hk.2.1, hmid w hi.2.2 hk.2.2⟩
    obtain ⟨hvl,hvr⟩ := cofactorBounds hV hv
    obtain ⟨hwl,hwr⟩ := cofactorBounds hV hw
    obtain ⟨hc,hc',hd⟩ := coefficientBounds (l := l) s hj htj ha ha' hb hV hvl hvr hwl hwr hgap
    rw [heq]
    exact h hY hY' hiY hkY hj hl htj htl hc hc' hd
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty, norm_zero]
    positivity

end Singmaster.Numeric.Bilinear
