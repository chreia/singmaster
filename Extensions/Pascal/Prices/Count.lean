module

public import Pascal.Prices.Geometry
public import Pascal.Products.DimensionBounds

/-!
# A block count uniform in the two rows and all certificate primes
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real Products

def ratioBound (A N : ℕ) : ℝ := log ((A*N^4:ℕ):ℝ)
def momentLoss : ℝ := 4*log 16

variable {K W τ B q₀ : ℝ} {A N D C P R e : ℕ}

theorem momentLoss_nonneg : 0 ≤ momentLoss :=
  mul_nonneg (by norm_num) (log_nonneg (by norm_num))

theorem ratioBound_nonneg (A N : ℕ) : 0 ≤ ratioBound A N :=
  log_natCast_nonneg _

theorem matrix_constant_eq (R e D C N P : ℕ) :
    matrixConstant R e ((D+C+3)*N*P) =
      matrixConstant R e ((D+C+3)*P) * N^4 := by
  unfold matrixConstant
  ring

theorem ratioBound_upper (ha : 0 < A) (k : ℕ) :
    ratioBound A (4^k) ≤ log A + 8*k := by
  simp only [ratioBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    log_mul (Nat.cast_pos.mpr ha).ne' (by positivity : ((4:ℝ)^k)^4 ≠ 0), log_pow]
  have hl : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow, Nat.cast_ofNat]
    linarith only [log_two_le_one]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]

/-- The order denominator, allowable width and all fixed arithmetic losses
can be chosen before this count. -/
theorem choose_count (hA : 0 < A) (hW : 0 ≤ W) (hτ : 0 < τ) (hB : 0 < B)
    (K q₀ : ℝ) (k₀ : ℕ) :
    ∃ k ≥ k₀, K + W*(ratioBound A (4^k) + q₀ + log 3) <
      2*(τ^2*(((4*4^k:ℕ):ℝ)*B)) := by
  let U := max 0 (K + W*(log A + q₀ + log 3))
  let V := 8*W
  let ε := 8*τ^2*B
  have hp : 0 < ε := by unfold ε; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max (k₀:ℝ) ((U+V)/ε))
  obtain ⟨hk₀,hk'⟩ := max_lt_iff.mp hk
  have hpow : (k:ℝ)+1 ≤ 2^k := by
    exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
  have hu : U ≤ U*2^k := le_mul_of_one_le_right (le_max_left _ _)
    (one_le_pow₀ (by norm_num))
  have hv : V*k ≤ V*2^k := mul_le_mul_of_nonneg_left (by linarith only [hpow])
    (by unfold V; positivity)
  have hh : U+V < 2^k*ε := ((div_lt_iff₀ hp).mp hk').trans_le
    (mul_le_mul_of_nonneg_right (by linarith only [hpow]) hp.le)
  refine ⟨k, Nat.cast_le.mp hk₀.le, ?_⟩
  calc
    _ ≤ (U+V)*2^k := by
      have h : K + W*(log A + q₀ + log 3) ≤ U := le_max_right _ _
      unfold V at hv ⊢
      linarith only [mul_le_mul_of_nonneg_left (ratioBound_upper hA k) hW, hu, hv, h]
    _ < 2^k*ε*2^k := mul_lt_mul_of_pos_right hh (by positivity)
    _ = _ := by
      unfold ε
      push_cast
      rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
      ring

theorem log_ratio_exp {x d : ℕ} (hd : 0 < d) (ha : 0 < A) (hn : 0 < N)
    (hx : x ≤ A*N^4*d) : (x:ℝ) ≤ exp (log d + ratioBound A N) := by
  have h : 0 < A*N^4 := by positivity
  rw [exp_add, ratioBound, exp_log (Nat.cast_pos.mpr hd), exp_log (Nat.cast_pos.mpr h),
    mul_comm]
  exact_mod_cast hx

theorem matrix_ratio_exp {x d : ℕ} (hd : 0 < d)
    (hR : 0 < R) (he : 0 < e) (hn : 0 < N) (hP : 0 < P)
    (hx : x ≤ matrixConstant R e ((D+C+3)*N*P)*d) :
    (x:ℝ) ≤ exp (log d + ratioBound (matrixConstant R e ((D+C+3)*P)) N) := by
  rw [matrix_constant_eq] at hx
  exact log_ratio_exp hd (matrixConstant_pos hR he (by positivity)) hn hx

end Singmaster.Prices
