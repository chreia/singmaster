module

public import Pascal.Prices.Basic
public import Pascal.Products.WordHeight

/-!
# Arithmetic comparisons with explicit letter costs

The integer bounds apply to the coefficient of the marked factor times
all helper coefficients. We charge the alphabet sizes separately. This
keeps the two tests uniform when the helpers are selected after the
ordinary matrices are constructed.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real Products

variable {t H m D C g x y V L b : ℕ} {a c d z : ℝ}

theorem log_of_exp_bound {u e : ℕ} (hu : u ≤ 2^e) : log u ≤ (e : ℝ) := by
  by_cases h : u = 0
  · simp [h]
  have h' : (u:ℝ) ≤ 2^e := by exact_mod_cast hu
  have h'' := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) h'
  rw [log_pow] at h''
  exact h''.trans ((mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg _)).trans_eq
    (mul_one _))

theorem log_bits_upper (ht : 0 < t) : log t ≤ (bits t : ℝ) :=
  log_of_exp_bound (lt_two_pow_bits ht).le

theorem log_height_lower (ht : 0 < t) (hb : 1 < bits t) :
    (dataHeight t : ℝ) ≤ 8 * log t := by
  have hl : (2:ℝ)^(dataHeight t) ≤ (t:ℝ)^4 := by exact_mod_cast two_pow_height_le ht hb
  have hh := log_le_log (by positivity) hl
  rw [log_pow, log_pow, Nat.cast_ofNat] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left half_le_log_two
    (Nat.cast_nonneg (α := ℝ) (dataHeight t))]

theorem sample_mass (ht : 0 < t) (hb : 24 ≤ bits t) :
    (bits t:ℝ)^3 / 2 ≤ ∑ p ∈ samplePrimes t, log p := by
  have ha : (bits t:ℝ)^3 ≤ (samplePrimes t).card := by
    exact_mod_cast samplePrimes_many ht hb
  calc
    _ ≤ ((samplePrimes t).card:ℝ) * (1/2) := by linarith only [ha]
    _ = ∑ _ ∈ samplePrimes t, (1/2:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun p hp => half_le_log_two.trans
      (log_le_log (by norm_num) (by exact_mod_cast (mem_samplePrimes hb hp).1.two_le))

def expense (V : ℕ) (z : ℝ) (m : ℕ) (a b : ℝ) : ℝ :=
  a + m*b + (m*z + V*(m*(2*log m)+log m))

def fee (V L m : ℕ) : ℕ := V * (m*(L+1)+3*m^2)

theorem volume_le {I : Type*} [Fintype I] (X : I → Type*) [∀ i, Fintype (X i)]
    (hx : ∀ i, Fintype.card (X i) ≤ 2^((L+1)*H)) :
    ∑ i, log (Fintype.card (X i)) ≤ (Fintype.card I:ℝ)*(L+1)*H := by
  apply (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_of_exp_bound (hx i)).trans_eq
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

theorem expense_fee (hm : 0 < m) (hH : 0 < H)
    (hz : z ≤ (V:ℝ)*(L+1)*H) :
    expense V z m a d ≤ a + m*d + (fee V L m:ℝ)*H := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hl : log m ≤ (m:ℝ) :=
    (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hs : (m:ℝ)*(2*log m)+log m ≤ 3*(m:ℝ)^2*H := by
    have hh : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
    linarith only [hh, hl, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hp' (sq_nonneg (m:ℝ))]
  unfold expense fee
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) V)]

theorem expense_bound (ht : 0 < t) (hb : 1 < bits t) (hm : 0 < m)
    (hf : 160*fee V L m ≤ bits t)
    (hz : z ≤ (V:ℝ)*(L+1)*dataHeight t) :
    expense V z m a d ≤ a + m*d + (dataHeight t:ℝ)*log t/20 := by
  have he : 160*(fee V L m:ℝ) ≤ (dataHeight t:ℝ) := by
    exact_mod_cast hf.trans (bits_le_height _)
  have he' : 20*(fee V L m:ℝ) ≤ log t := by
    linarith only [he, log_height_lower ht hb]
  apply (expense_fee hm (height_pos _) hz).trans
  linarith only [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) (dataHeight t))]

def xi (D : ℕ) : ℝ := 1 / (10*(D:ℝ))

theorem xi_mem (hD : 0 < D) : xi D ∈ Set.Ioo (0:ℝ) 1 := by
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  unfold xi
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem comparison_low (w : WordBounds t H D C g x y)
    (ht : 1 < t) (hH : 0 < H) (hD : 0 < D) (hx : 0 < x) :
    log x + (H:ℝ)*log t/20 < (1-xi D)*log g := by
  have hl : (x:ℝ)^6 * (t:ℝ)^H ≤ (g:ℝ)^6 := by exact_mod_cast w.low
  have hh : (g:ℝ) ≤ (t:ℝ)^(D*H) := by exact_mod_cast w.gcd_le
  have hg : 0 < g := Nat.pos_of_ne_zero <| by
    intro he
    rw [he, Nat.cast_zero, zero_pow (by decide)] at hl
    exact (not_le_of_gt (by positivity)) hl
  have hl' := log_le_log (by positivity) hl
  have hh' := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    Nat.cast_ofNat] at hl'
  rw [log_pow, Nat.cast_mul] at hh'
  have hξ : xi D * log g ≤ (H:ℝ)*log t/10 := by
    rw [xi, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith only [hh']
  have ht' := log_pos (show 1 < (t:ℝ) by exact_mod_cast ht)
  linarith only [hl', hξ, mul_pos (Nat.cast_pos.mpr hH : 0 < (H:ℝ)) ht']

theorem comparison_high (w : WordBounds t (dataHeight t) D C g x y)
    (ht : 0 < t) (hb : 24 ≤ bits t) (hy : 0 < y)
    (hb' : 16*(2*(D+C+2)+2) < bits t) :
    2*(log y + (dataHeight t:ℝ)*log t/20) < ∑ p ∈ samplePrimes t, log p := by
  let M := 2*(D+C+2)+1
  have hM : 16*((M:ℝ)+1) < (bits t:ℝ) := by
    exact_mod_cast (show 16*(M+1) < bits t from hb')
  have hy' : (y:ℝ) ≤ (t:ℝ)^(M*dataHeight t) := by exact_mod_cast w.high
  have hl := log_le_log (by positivity) hy'
  rw [log_pow, Nat.cast_mul] at hl
  have hH : (dataHeight t:ℝ) ≤ 4*(bits t:ℝ) := by
    exact_mod_cast height_le_bits (t := t) (by omega)
  have hb₀ : 0 < (bits t:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := mul_le_mul hH (log_bits_upper ht) (log_natCast_nonneg t) (by positivity)
  calc
    _ ≤ 2*((M:ℝ)+1)*(dataHeight t*log t) := by
      linarith only [hl, mul_nonneg (Nat.cast_nonneg (α := ℝ) (dataHeight t))
        (log_natCast_nonneg t)]
    _ ≤ 2*((M:ℝ)+1)*(4*(bits t:ℝ)*bits t) := mul_le_mul_of_nonneg_left h (by positivity)
    _ < (bits t:ℝ)^3 / 2 := by
      linarith only [mul_lt_mul_of_pos_right hM (show 0 < (bits t:ℝ)^2 by positivity)]
    _ ≤ _ := sample_mass ht hb

def expenseThreshold (V L m D C : ℕ) :=
  max 24 (max (160*fee V L m) (16*(2*(D+C+2)+2)+1))

/-- The two strict scalar tests for all selected subsets of the helper primes. -/
theorem expense_tests (w : WordBounds t (dataHeight t) D C g x y)
    (ht : 1 < t) (hm : 0 < m) (hD : 0 < D) (hx : 0 < x) (hy : 0 < y)
    (hb : expenseThreshold V L m D C ≤ bits t)
    (hz : z ≤ (V:ℝ)*(L+1)*dataHeight t)
    (hl : c+m*d ≤ log x) (hh : a+m*d ≤ log y) :
    2*expense V z m a d < ∑ p ∈ samplePrimes t, log p ∧
    xi D ∈ Set.Ioo (0:ℝ) 1 ∧ expense V z m c d < (1-xi D)*log g := by
  unfold expenseThreshold at hb
  obtain ⟨hb₀,hb₁,hb₂⟩ := (max_le_iff.mp hb).imp_right max_le_iff.mp
  have ht' : 0 < t := by omega
  have hb' : 1 < bits t := by omega
  refine ⟨?_, xi_mem hD, ?_⟩
  · apply lt_of_le_of_lt _ (comparison_high w ht' hb₀ hy (by omega))
    exact mul_le_mul_of_nonneg_left ((expense_bound ht' hb' hm hb₁ hz).trans
      (add_le_add_left hh _)) (by norm_num)
  · exact ((expense_bound ht' hb' hm hb₁ hz).trans (add_le_add_left hl _)).trans_lt
      (comparison_low w ht (height_pos _) hD hx)

theorem expense_factor {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    log u + m*log v = log ((u*v^m:ℕ):ℝ) := by
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]

end Singmaster.Prices
