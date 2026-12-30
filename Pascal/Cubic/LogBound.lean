module

public import Pascal.Cubic.LogSeries

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Real Finset

theorem log_sandwich {d : ℝ} (hd : 0 < d) :
    1/(d+1) ≤ log (d+1) - log d ∧ log (d+1) - log d ≤ 1/d := by
  have hp : 0 < d+1 := by positivity
  have hq : 0 < (d+1)/d := by positivity
  rw [← log_div hp.ne' hd.ne']
  constructor
  · refine le_trans ?_ (one_sub_inv_le_log_of_pos hq)
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)
  · refine (log_le_sub_one_of_pos hq).trans ?_
    exact le_of_eq (by field_simp; ring)

theorem pow_sandwich {D u v : ℝ} (hu : 0 ≤ v) (hv : v ≤ u)
    (hee : D*(u-v) = u*v) (k : ℕ) :
    (k:ℝ)*v^(k+1) ≤ D*(u^k-v^k) ∧ D*(u^k-v^k) ≤ (k:ℝ)*u^(k+1) := by
  have hu₀ : 0 ≤ u := hu.trans hv
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : D*(u^(k+1)-v^(k+1)) = u*(D*(u^k-v^k)) + u*v*v^k := by
      rw [← hee, pow_succ, pow_succ]
      ring
    rw [eq, Nat.cast_succ]
    constructor
    · calc
        _ = v*((k:ℝ)*v^(k+1)) + v*v*v^k := by ring
        _ ≤ _ := by
          exact add_le_add (mul_le_mul hv ih.1 (by positivity) hu₀) (by gcongr)
    · calc
        _ ≤ u*((k:ℝ)*u^(k+1)) + u*u*u^k := by
          exact add_le_add (mul_le_mul_of_nonneg_left ih.2 hu₀) (by gcongr)
        _ = _ := by ring

theorem kc_bound {D d : ℝ} (hD : 0 < D) (hd : D ≤ d) (k : ℕ) :
    |kc D d k| ≤ (D/d)^k - (D/(d+1))^k := by
  have hd₀ := lt_of_lt_of_le hD hd
  have h₁ : 0 < d+1 := by linarith
  match k with
  | 0 => simp [kc]
  | 1 =>
    have h := log_sandwich hd₀
    rw [kc, abs_of_nonneg (mul_nonneg hD.le (sub_nonneg.mpr h.1)), pow_one, pow_one]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h.2 (le_refl (1/(d+1)))) hD.le).trans
      (le_of_eq (by ring))
  | k+2 =>
    set u := D/d
    set v := D/(d+1)
    have hu : 0 < u := by unfold u; positivity
    have hv : 0 < v := by unfold v; positivity
    have ht : v ≤ u := by unfold u v; gcongr; linarith
    have hu₀ : d*u = D := by unfold u; field_simp
    have hv₀ : (d+1)*v = D := by unfold v; field_simp
    have hee : D*(u-v) = u*v := by unfold u v; field_simp; ring
    have h := pow_sandwich hv.le ht hee (k+1)
    rw [Nat.cast_succ] at h
    have hx : d*(u^(k+2)-v^(k+2)) = D*(u^(k+1)-v^(k+1)) + v^(k+2) := by
      rw [pow_succ' u (k+1), pow_succ' v (k+1)]
      linear_combination u^(k+1) * hu₀ - v^(k+1) * hv₀
    rw [kc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hx]
    have hk : 0 < (k:ℝ)+1 := by positivity
    have hl : 0 < (k:ℝ)+2 := by positivity
    have h₀ := pow_le_pow_left₀ hv.le ht (k+2)
    rw [abs_le]
    constructor <;> field_simp
    · have ht' := mul_nonneg (sub_nonneg.mpr h₀)
        (show 0 ≤ ((k:ℝ)+1)^2 by positivity)
      linarith only [ht', h.2]
    · have ht' := mul_nonneg (sub_nonneg.mpr h₀)
        (show 0 ≤ ((k:ℝ)+1)*((k:ℝ)+2) by positivity)
      linarith only [ht', h.1]

end Singmaster.Cubic


