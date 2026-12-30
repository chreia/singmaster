module

public import Pascal.Numeric.BilinearCS
public import Pascal.Numeric.BilinearPair

/-!
# A dyadic Type II estimate

The bound is uniform in the coefficients within their indicated ranges.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric

open Finset Real

namespace Bilinear

variable {T : ℕ} {P V a b : ℝ} {j l : ℕ}

theorem doubleSum (s : Scale T P) (h : IntCancel T P)
    (hj : 1 ≤ j) (hl : 1 ≤ l) (htj : 1000*j ≤ T) (htl : 1000*l ≤ T)
    (ha : P ^ (4/(T:ℝ)) ≤ |a|) (ha' : |a| ≤ P ^ ((T:ℝ)/1000))
    (hb : |b| ≤ |a| * P ^ (-4/(T:ℝ)))
    (hV : P ^ (1/(4:ℝ)) ≤ V) (hV' : V ≤ 4 * P ^ (3/(4:ℝ))) :
    ∑ v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊, ∑ w ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊, corr P V a b j l v w ≤
      (2*V) * (14 * V * (P/V) * P ^ (-sigma T)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sizeBounds s hV hV'
  have hp := lt_trans zero_lt_one s.pos
  have hv := lt_of_lt_of_le zero_lt_one h₁
  have hcard := cardCofactors hv
  have hR : P ^ (-1/(T:ℝ)) ≤ P ^ (-sigma T) := by
    apply Real.rpow_le_rpow_of_exponent_le s.pos.le
    rw [neg_div]
    exact neg_le_neg (sigmaBound s)
  calc
    _ ≤ ∑ _v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊, 14 * V * (P/V) * P ^ (-sigma T) := by
      apply sum_le_sum
      intro v hvm
      exact rowSum hv (by positivity) h₄ hR hcard (corr P V a b j l v) v
        (fun w _ => corrTriv hp hv a b j l v w)
        (fun w hw => corrFar s h hj hl htj htl ha ha' hb hv h₂ h₃ hvm hw)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem rewriteSum (hp : 0 < P) (hV : 0 < V) (hY : P/V ≤ P)
    (a b : ℝ) (j l : ℕ) (A B : ℕ → ℝ) :
    (∑ u ∈ Icc 1 ⌊4*P⌋₊, ∑ v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊,
      if u*v ∈ band P then ((A u:ℂ)*(B v:ℂ))*eC (phase P a b j l (u*v)) else 0)
    = ∑ u ∈ Icc 1 ⌊4*(P/V)⌋₊, ∑ v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊,
        (A u:ℂ)*(B v:ℂ)*kernel P a b j l u v := by
  have hsub : Icc 1 ⌊4*(P/V)⌋₊ ⊆ Icc 1 ⌊4*P⌋₊ := by
    intro u hu
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
    exact mem_Icc.mpr ⟨h₁,h₂.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left hY (by norm_num)))⟩
  symm
  refine (sum_subset hsub ?_).trans ?_
  · intro u hu hn
    apply sum_eq_zero
    intro v hv
    have he : u*v ∉ band P := fun hb =>
      hn (mem_Icc.mpr ⟨(mem_Icc.mp hu).1, (Nat.le_floor_iff (by positivity)).mpr
        (supportBounds hp hV hv hb).2⟩)
    simp [kernel, he]
  · exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp [kernel, mul_ite]

theorem finalSquare (s : Scale T P) (hv : 0 < V) :
    4 * (P/V) * (10 * log P)^2 * ((2*V) * (14 * V * (P/V) * P ^ (-sigma T))) ≤
      (10^6 * P * P ^ (-sigma T / 2) * (log P)^3)^2 := by
  have hp := lt_trans zero_lt_one s.pos
  have hlog : 1 ≤ log P := s.log_one
  have he : (P ^ (-sigma T / 2)) ^ (2:ℕ) = P ^ (-sigma T) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    congr 1
    push_cast
    ring
  have hl : (log P)^2 ≤ (log P)^6 := pow_le_pow_right₀ hlog (by decide)
  calc
    _ = 11200 * (log P)^2 * (P^2 * P ^ (-sigma T)) := by field_simp; ring
    _ ≤ (10^6 : ℝ)^2 * (log P)^6 * (P^2 * P ^ (-sigma T)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num) hl (sq_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, he]; ring

end Bilinear

open Bilinear

/-- A dyadic Type II block. The bound only uses the integer cancellation estimate
on the pairwise intersections of the summation intervals. -/
theorem bilinear {T : ℕ} {P V a b : ℝ} {j l : ℕ} (s : Scale T P) (h : IntCancel T P)
    (hj : 1 ≤ j) (hl : 1 ≤ l) (htj : 1000*j ≤ T) (htl : 1000*l ≤ T)
    (ha : P ^ (4/(T:ℝ)) ≤ |a|) (ha' : |a| ≤ P ^ ((T:ℝ)/1000))
    (hb : |b| ≤ |a| * P ^ (-4/(T:ℝ)))
    (hV : P ^ (1/(4:ℝ)) ≤ V) (hV' : V ≤ 4 * P ^ (3/(4:ℝ)))
    (A B : ℕ → ℝ) (hA : ∀ u : ℕ, |A u| ≤ 1)
    (hB : ∀ v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊, |B v| ≤ 10*log P) :
    ‖∑ u ∈ Icc 1 ⌊4*P⌋₊, ∑ v ∈ Ioc ⌊V⌋₊ ⌊2*V⌋₊,
      if u*v ∈ band P then ((A u:ℂ)*(B v:ℂ))*eC (phase P a b j l (u*v)) else 0‖ ≤
      10^6 * P * P ^ (-sigma T / 2) * (log P)^3 := by
  have hp := lt_trans zero_lt_one s.pos
  have hv := lt_of_lt_of_le zero_lt_one (sizeBounds s hV hV').1
  have hlog := Real.log_pos s.pos
  have hY : P/V ≤ P := (sizeBounds s hV hV').2.2.1
  rw [rewriteSum hp hv hY]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hcs := cauchy (Icc 1 ⌊4*(P/V)⌋₊) (Ioc ⌊V⌋₊ ⌊2*V⌋₊)
    (fun u => (A u:ℂ)) (fun v => (B v:ℂ)) (kernel P a b j l) (10 * log P)
    (fun u => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hA u)
    (fun v hv => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hB v hv)
  have hsum := doubleSum s h hj hl htj htl ha ha' hb hV hV'
  refine hcs.trans (le_trans ?_ (finalSquare s hv))
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (cardOuter (by positivity)) (sq_nonneg _))
    hsum (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

end Singmaster.Numeric
