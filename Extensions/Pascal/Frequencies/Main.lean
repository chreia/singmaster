module

public import Pascal.Frequencies.Asymptotics
public import Pascal.Frequencies.Global

/-!
# Multiplicity-four asymptotics from sparse uniqueness

For every fixed r, the terms through column r account for all but
order X to the power 1/(r+1). The leading coefficient of this remainder
is determined by the next column.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Frequencies

open Filter Asymptotics Finset
open scoped Topology

variable {r : ℕ}

theorem series_succ (hr : 1 ≤ r) (X : ℕ) :
    series X (r+1) = series X r + term X (r+1) :=
  sum_Icc_succ_top (by omega) _

/-- The position count itself has the expansion without any uniqueness assumption. -/
theorem position_expansion (hr : 0 < r) :
    (fun X : ℕ => (total X:ℝ) - series X r) =o[atTop] fun X => (X:ℝ)^(1/(r:ℝ)) := by
  have ha : 0 < 1/(r:ℝ) := by positivity
  have hc := (log2_power 0 ha).const_mul_left ((r:ℝ)*r + r)
  simp only [pow_zero, mul_one] at hc
  refine (isBigO_of_le _ ?_).trans_isLittleO (hc.add (tail_small hr))
  intro X
  have h₁ : (roots X r:ℝ) ≤ (total X:ℝ) + (r:ℝ)*r := by
    have he := (roots_le_columns X r).trans (Nat.add_le_add_right (columns_le_total X r) _)
    exact_mod_cast he
  have h₂ := series_le_roots X r
  have h₃ := real_upper X r
  have h₄ := mul_nonneg (Nat.cast_nonneg (Nat.log2 X) : (0:ℝ) ≤ _) (term_nonneg X (r+1))
  have h₅ : 0 ≤ (r:ℝ)*r + r := by positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₄],by linarith only [h₃,h₅]⟩

/-- Expansion of the number of distinct values occurring exactly four times. -/
theorem four_expansion (hs : Affine.FullSparse) (hr : 0 < r) :
    (fun X : ℕ => (exactly 4 X:ℝ) - series X r) =o[atTop]
      fun X => (X:ℝ)^(1/(r:ℝ)) := by
  obtain ⟨D,B,h⟩ := full_sparse.mp hs
  exact h.expansion hr (fun _ => le_rfl) (fun X => (h.exactly_four X).1)

/-- Including multiplicities above four leaves every coefficient unchanged. -/
theorem at_least_four_expansion (hs : Affine.FullSparse) (hr : 0 < r) :
    (fun X : ℕ => (atLeast 4 X:ℝ) - series X r) =o[atTop]
      fun X => (X:ℝ)^(1/(r:ℝ)) := by
  obtain ⟨D,B,h⟩ := full_sparse.mp hs
  exact h.expansion hr exact_le_at_least at_least_le_total

/-- The count of distinct values represented beyond the two outer columns. -/
theorem represented_expansion (hs : Affine.FullSparse) (hr : 0 < r) :
    (fun X : ℕ => (atLeast 3 X:ℝ) - series X r) =o[atTop]
      fun X => (X:ℝ)^(1/(r:ℝ)) := by
  obtain ⟨D,B,h⟩ := full_sparse.mp hs
  apply h.expansion hr
  · intro X
    rw [split_count 3]
    exact (exact_le_at_least X).trans (Nat.le_add_left _ _)
  · intro X
    rw [split_count 3,total_identity,Nat.add_comm (exactly 3 X)]
    exact Nat.le_add_right ..

theorem four_remainder (hs : Affine.FullSparse) (hr : 1 ≤ r) :
    (fun X : ℕ => (exactly 4 X:ℝ) - series X r) =O[atTop]
      fun X => (X:ℝ)^(1/((r+1:ℕ):ℝ)) := by
  have h := (four_expansion hs (Nat.succ_pos r)).add_isBigO (term_bigO (r+1))
  refine h.congr (fun X => ?_) (fun _ => rfl)
  rw [series_succ hr, ← sub_sub, sub_add_cancel]

theorem four_next_limit (hs : Affine.FullSparse) (hr : 1 ≤ r) :
    Tendsto (fun X : ℕ => ((exactly 4 X:ℝ) - series X r) / (X:ℝ)^(1/((r+1:ℕ):ℝ)))
      atTop (𝓝 (((r+1).factorial:ℝ)^(1/((r+1:ℕ):ℝ)))) := by
  have h := (four_expansion hs (Nat.succ_pos r)).tendsto_div_nhds_zero.add_const
    (((r+1).factorial:ℝ)^(1/((r+1:ℕ):ℝ)))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hp := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) (1/((r+1:ℕ):ℝ))).ne'
  rw [series_succ hr, term, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ← sub_sub, sub_div, mul_div_cancel_right₀ _ hp, sub_add_cancel]

theorem four_sqrt (hs : Affine.FullSparse) :
    Tendsto (fun X : ℕ => (exactly 4 X:ℝ) / Real.sqrt X) atTop (𝓝 (Real.sqrt 2)) := by
  simpa [series, Real.sqrt_eq_rpow, Nat.factorial] using four_next_limit hs (r := 1) le_rfl

end Singmaster.Frequencies
