module

public import Wide.Polarization.Linear.API
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive weighted moments

A pointwise square bound combines the second and fourth moments.
The argument is uniform in the number of columns.
-/

@[expose] public section

namespace Singmaster.Polarization.Linear.Moments

variable {σ ι : Type} [Fintype σ] [Fintype ι]

private theorem local_bound {r d : ℝ} (hd : 0 ≤ d) (hr : d ≤ r) (s V : ℝ) :
    4 * V * r^2 * s^2 - r^2 * s^4 - 16 * r * V^2 * d ≤
      (4 * V * r) * ((r - 2*d) * s^2) := by
  linarith only [sq_nonneg (r*s^2 - 4*d*V),
    mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hr)) (sq_nonneg V)]

private theorem positive {r V N : ℝ} (hr : 0 < r) (hV : 0 < V) (hN : 0 < N)
    (s d : σ → ℝ) (hd : ∀ b, 0 ≤ d b) (hrd : ∀ b, d b ≤ r)
    (hw : 50 * (∑ b, d b) ≤ N*r)
    (h₂ : (∑ b, s b^2) = N*V)
    (h₄ : (∑ b, s b^4) ≤ 3*N*V^2) :
    0 < ∑ b, (r - 2*d b) * s b^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => local_bound (hd b) (hrd b) (s b) V)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at h
  rw [h₂] at h
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*V*r by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left h₄ (sq_nonneg r),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ r*V^2 by positivity),
    show 0 < r^2*N*V^2 by positivity]

theorem weighted_pos [Nonempty σ] {A : σ → ι → ℤ} (h : Moments A)
    {q : ℕ} (hq : 2 ≤ q) (d : σ → ℕ) (hd : ∀ b, d b < q)
    (hs : 100 * ∑ b, d b ≤ Fintype.card σ * q) (v : ι → ℝ) (hv : v ≠ 0) :
    0 < ∑ b, ((q:ℝ) - 1 - 2*d b) * (∑ i, (A b i:ℝ)*v i)^2 := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hN : (0:ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hV : 0 < ∑ i, (v i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
  have hsum : (100:ℝ) * (∑ b, (d b:ℝ)) ≤ Fintype.card σ * (q:ℝ) := by exact_mod_cast hs
  refine positive (by linarith : 0 < (q:ℝ) - 1) hV hN
    (fun b => ∑ i, (A b i:ℝ)*v i) (fun b => (d b:ℝ))
    (fun b => Nat.cast_nonneg _) ?_ ?_ (h.second v) (h.fourth v)
  · intro b
    rw [le_sub_iff_add_le]
    exact_mod_cast hd b
  · linarith only [hsum,mul_le_mul_of_nonneg_left hq' hN.le]

end Singmaster.Polarization.Linear.Moments

