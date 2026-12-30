module

public import Pascal.Cubic.LogBound
public import Pascal.Cubic.Series
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Real Finset Filter Topology

def correction (n : ℕ) : ℝ := log n.factorial - n * log n + n

theorem correction_succ (n : ℕ) : correction (n+1) - correction n = 1 - g n := by
  rw [correction, correction, g, Nat.factorial_succ, Nat.cast_mul]
  rw [log_mul (by positivity) (by positivity)]
  push_cast
  ring

theorem tends_g (N : ℕ) : Tendsto (fun j : ℕ => g (N+j)) atTop (𝓝 1) := by
  have h : Tendsto (fun j : ℕ => (((N+j:ℕ):ℝ)+1)⁻¹) atTop (𝓝 0) :=
    by
      apply tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.comp (show Tendsto (fun j : ℕ => N+j) atTop atTop by
          exact tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id)))
  have hb := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  rw [sub_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with j hj
    let d : ℝ := N+j
    have hd : 0 < d := by unfold d; positivity
    simp only [Nat.cast_add]
    change 1-(d+1)⁻¹ ≤ d * (log (d+1)-log d)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_sandwich hd).1 hd.le)
    exact le_of_eq (by field_simp; ring)
  · filter_upwards [eventually_gt_atTop 0] with j hj
    let d : ℝ := N+j
    have hd : 0 < d := by unfold d; positivity
    change d * (log (d+1)-log d) ≤ 1
    exact (mul_le_mul_of_nonneg_left (log_sandwich hd).2 hd.le).trans (le_of_eq (by field_simp))



theorem correction_tail (N : ℕ) :
    Tendsto (fun j : ℕ => correction (N+j) - correction j) atTop (𝓝 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub (tends_g N)).add ih
    rw [sub_self, zero_add] at ht
    refine ht.congr (fun j => ?_)
    rw [← Nat.cast_add, ← correction_succ, Nat.succ_add, Nat.succ_eq_add_one]
    ring

theorem correction_sum (D N J : ℕ) :
    ∑ i ∈ range J, (g (N+i)-g (D+i)) =
       (correction N - correction D) -
        ((correction (N+J) - correction J) - (correction (D+J) - correction J)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, ← Nat.cast_add, ← Nat.cast_add]
    have h₁ := correction_succ (N+J)
    have h₂ := correction_succ (D+J)
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    linarith


def truncC (D : ℝ) (j k : ℕ) : ℝ := ∑ i ∈ range j, kc D (D+i) k

theorem coefficient_sum {D : ℝ} (hD : 0 < D) (j k : ℕ) :
    ∑ i ∈ range j, |kc D (D+i) k| ≤ 1 := by
  let q : ℕ → ℝ := fun i => (D/(D+i)) ^ k
  calc
    _ ≤ ∑ i ∈ range j, (q i - q (i+1)) := by
      apply sum_le_sum
      intro i _
      simp only [q, Nat.cast_succ, ← add_assoc]
      exact kc_bound hD (by simp) _
    _ ≤ 1 := by
      rw [sum_range_sub']
      have hp : 0 ≤ q j := by unfold q; positivity
      exact (sub_le_self _ hp).trans (by simp [q, hD.ne'])

theorem truncC_limit {D : ℝ} (hD : 0 < D) :
    ∃ c : ℕ → ℝ, Bdd c ∧ ∀ k, Tendsto (fun j => truncC D j k) atTop (𝓝 (c k)) := by
  let c : ℕ → ℝ := fun k => ∑' i : ℕ, kc D (D+i) k
  have h (k : ℕ) : Summable (fun i : ℕ => kc D (D+i) k) :=
    summable_of_sum_range_norm_le (c := 1) (fun j => coefficient_sum hD j k)
  have h' (k : ℕ) : Tendsto (fun j => truncC D j k) atTop (𝓝 (c k)) :=
    (h k).tendsto_sum_tsum_nat
  refine ⟨c, fun k => ?_, h'⟩
  exact le_of_tendsto' (h' k).abs (fun j => (abs_sum_le_sum_abs _ _).trans (coefficient_sum hD j k))



theorem correction_series {D : ℕ} (h : 0 < D) :
    ∃ c : ℕ → ℝ, Bdd c ∧ ∀ (N : ℕ) (t : ℝ), |t| ≤ 1/2 → (N:ℝ) = D + D*t →
       correction N - correction D = series c t := by
  have hD : 0 < (D:ℝ) := by positivity
  obtain ⟨c,hc,hl⟩ := truncC_limit hD
  refine ⟨c,hc,?_⟩
  intro N t ht hn
  have hs (j : ℕ) :
      ∑' k, truncC D j k * t^k = ∑ i ∈ range j, (g (N+i)-g (D+i)) := by
    simp only [truncC, sum_mul]
    refine (hasSum_sum (fun i _ => ?_)).tsum_eq
    rw [show (N:ℝ)+i = (D+i) + D*t by rw [hn]; ring]
    exact hasK hD (by simp) (by linarith)
  have h₁ := tendsto_tsum_of_dominated_convergence
    (f := fun j k => truncC D j k * t^k) (g := fun k => c k * t^k) geometric.summable
    (fun k => (hl k).mul_const _) (Eventually.of_forall fun j k =>
      series_term (c := truncC D j) (v := t) (fun l =>
        (abs_sum_le_sum_abs _ _).trans (coefficient_sum hD j l)) ht k)
  simp only [hs, correction_sum] at h₁
  have h₂ := (tendsto_const_nhds (x:=correction N - correction D)).sub
    ((correction_tail N).sub (correction_tail D))
  rw [sub_zero, sub_zero] at h₂
  exact tendsto_nhds_unique h₂ h₁

end Singmaster.Cubic

