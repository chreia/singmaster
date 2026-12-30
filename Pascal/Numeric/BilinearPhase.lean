module

public import Pascal.Numeric.API

/-!
# The phase on two separated cofactors

On a dyadic cofactor interval, differencing retains a full power margin in
the coefficient of the dominant reciprocal power.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Bilinear

open Finset Real

variable {T : ℕ} {P V a b : ℝ} {j l : ℕ}

theorem hundred (s : Scale T P) : 100 ≤ (T : ℝ) := by
  have h := s.large
  exact_mod_cast (show 100 ≤ T by omega)

theorem invBound (s : Scale T P) : 1 / (T : ℝ) ≤ 1 / 20 := by
  have ht := hundred s
  have ht' : 0 < (T : ℝ) := by linarith
  rw [div_le_iff₀ ht']
  linarith

theorem sigmaBound (s : Scale T P) : sigma T ≤ 1 / (T : ℝ) := by
  have ht := hundred s
  have ht' : 0 < (T : ℝ) := by linarith
  apply s.small.trans
  have hp : (T : ℝ) ≤ (T : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ (T : ℝ) by linarith) (show 1 ≤ 3 by decide)
  exact one_div_le_one_div_of_le ht' (by linarith)

theorem powerBound (s : Scale T P) : (2 : ℝ) ^ (10*T) ≤ P ^ (1 / (T : ℝ)) := by
  have ht := hundred s
  calc
    _ ≤ (10*(T:ℝ))^(10*T) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ P ^ (1/(100*(T:ℝ)^3)) := s.powers.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le s.pos.le (by
      have ht' : 0 < (T : ℝ) := by linarith
      have hp : (T : ℝ) ≤ (T : ℝ) ^ 3 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ (T : ℝ) by linarith) (show 1 ≤ 3 by decide)
      exact one_div_le_one_div_of_le ht' (by linarith))

theorem sizeBounds (s : Scale T P)
    (hV : P ^ (1/(4:ℝ)) ≤ V) (hV' : V ≤ 4 * P ^ (3/(4:ℝ))) :
    1 ≤ V ∧ P ^ (1/(5:ℝ)) ≤ P/V ∧ P/V ≤ P ∧ 1 ≤ V * P ^ (-1/(T:ℝ)) := by
  have hp := s.pos
  have hp' : 0 < P := by linarith
  have hv : 1 ≤ V := (Real.one_le_rpow hp.le (by norm_num : (0:ℝ) ≤ 1/4)).trans hV
  have hv' : 0 < V := by linarith
  have ht := s.large
  have h4 : (4 : ℝ) ≤ P ^ (1/(20:ℝ)) := by
    calc
      (4 : ℝ) = (2:ℝ) ^ (2:ℕ) := by norm_num
      _ ≤ (2:ℝ) ^ (10*T) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := (powerBound s).trans (Real.rpow_le_rpow_of_exponent_le hp.le (invBound s))
  refine ⟨hv, ?_, div_le_self hp'.le hv, ?_⟩
  · rw [le_div_iff₀ hv']
    calc
      _ ≤ P ^ (1/(5:ℝ)) * (P ^ (1/(20:ℝ)) * P ^ (3/(4:ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (hV'.trans (mul_le_mul_of_nonneg_right h4 (by positivity))) (by positivity)
      _ = P := by rw [← Real.rpow_add hp', ← Real.rpow_add hp']; norm_num
  · rw [neg_div, Real.rpow_neg hp'.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hp.le (by linarith [invBound s])).trans hV

def deltaCoeff (V : ℝ) (j : ℕ) (v w : ℝ) : ℝ := (V / v)^j - (V / w)^j

theorem deltaUpper {v w : ℝ} (hv : V ≤ v) (hw : V ≤ w) (hp : 0 < V) (j : ℕ) :
    |deltaCoeff V j v w| ≤ 1 := by
  have hb : ∀ x : ℝ, V ≤ x → 0 ≤ (V/x)^j ∧ (V/x)^j ≤ 1 := by
    intro x hx
    have hx' := hp.trans_le hx
    exact ⟨by positivity, pow_le_one₀ (by positivity) (by rwa [div_le_one hx'])⟩
  obtain ⟨h₁, h₂⟩ := hb v hv
  obtain ⟨h₃, h₄⟩ := hb w hw
  rw [deltaCoeff, abs_sub_le_iff]
  constructor <;> linarith

theorem deltaPos {v w R : ℝ} (hj : 1 ≤ j) (hV : 0 < V)
    (hv : V ≤ v) (hw : w ≤ 2*V) (hR : 0 < R) (hgap : V * R < w - v) :
    R / (2:ℝ)^(j+1) ≤ deltaCoeff V j v w := by
  have hv' := hV.trans_le hv
  have hvw : v < w := by linarith [mul_pos hV hR]
  have hw' := hv'.trans hvw
  have hv2 : 1/2 ≤ V / v := by rw [le_div_iff₀ hv']; linarith
  have hRatio : (v/w)^j ≤ v/w := by
    have h₀ : v/w ≤ 1 := by rw [div_le_one hw']; exact hvw.le
    simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ v/w) h₀ hj
  have hFrac : R / 2 ≤ 1 - (v/w)^j := by
    have h : v/w ≤ 1 - R/2 := by
      rw [div_le_iff₀ hw']
      linarith [mul_le_mul_of_nonneg_right hw hR.le]
    linarith
  calc
    _ = (1/(2:ℝ))^j * (R/2) := by rw [div_pow, one_pow, pow_succ]; ring
    _ ≤ (V/v)^j * (1 - (v/w)^j) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hv2 j) hFrac (by positivity) (by positivity)
    _ = _ := by
      rw [mul_sub, mul_one, ← mul_pow, div_mul_div_cancel₀ hv'.ne', deltaCoeff]

theorem deltaLower {v w : ℝ} (s : Scale T P) (hj : 1 ≤ j) (htj : 1000*j ≤ T)
    (hV : 0 < V) (hv : V ≤ v) (hv' : v ≤ 2*V) (hw : V ≤ w) (hw' : w ≤ 2*V)
    (hgap : V * P ^ (-1/(T:ℝ)) < |v - w|) :
    P ^ (-2/(T:ℝ)) ≤ |deltaCoeff V j v w| := by
  have hp : 0 < P := lt_trans zero_lt_one s.pos
  have hR : 0 < P ^ (-1/(T:ℝ)) := by positivity
  have ht := s.large
  have h2 : (2:ℝ)^(j+1) ≤ P ^ (1/(T:ℝ)) :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans (powerBound s)
  calc
    _ = P ^ (-1/(T:ℝ)) / P ^ (1/(T:ℝ)) := by
      rw [← Real.rpow_sub hp]
      congr 1
      ring
    _ ≤ P ^ (-1/(T:ℝ)) / (2:ℝ)^(j+1) := div_le_div_of_nonneg_left hR.le (by positivity) h2
    _ ≤ _ := by
      rcases le_total v w with hvw|hwv
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvw)] at hgap
        exact (deltaPos hj hV hv hw' hR hgap).trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.mpr hwv)] at hgap
        rw [deltaCoeff, abs_sub_comm]
        exact (deltaPos hj hV hw hv' hR hgap).trans (le_abs_self _)


theorem coefficientBounds {v w : ℝ} (s : Scale T P) (hj : 1 ≤ j) (htj : 1000*j ≤ T)
    (ha : P ^ (4/(T:ℝ)) ≤ |a|) (ha' : |a| ≤ P ^ ((T:ℝ)/1000))
    (hb : |b| ≤ |a| * P ^ (-4/(T:ℝ)))
    (hV : 0 < V) (hv : V ≤ v) (hv' : v ≤ 2*V) (hw : V ≤ w) (hw' : w ≤ 2*V)
    (hgap : V * P ^ (-1/(T:ℝ)) < |v - w|) :
    P ^ (1/(T:ℝ)) ≤ |a * deltaCoeff V j v w| ∧
    |a * deltaCoeff V j v w| ≤ P ^ ((T:ℝ)/100) ∧
    |b * deltaCoeff V l v w| ≤ |a * deltaCoeff V j v w| * P ^ (-1/(T:ℝ)) := by
  have hp : 0 < P := lt_trans zero_lt_one s.pos
  have ht : 0 < (T:ℝ) := by linarith [hundred s]
  have hΔ := deltaLower s hj htj hV hv hv' hw hw' hgap
  have hup (x : ℝ) (i : ℕ) : |x * deltaCoeff V i v w| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (deltaUpper hv hw hV i)
  refine ⟨?_, (hup a j).trans (ha'.trans (Real.rpow_le_rpow_of_exponent_le s.pos.le
    (by linarith))), (hup b l).trans (hb.trans ?_)⟩
  · rw [abs_mul]
    refine le_trans ?_ (mul_le_mul ha hΔ (by positivity) (abs_nonneg _))
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le s.pos.le (by field_simp; linarith)
  · rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hΔ (by positivity))
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le s.pos.le (by field_simp; linarith)

theorem subPhase (P a b : ℝ) (j l u v w : ℕ) (hV : 0 < V) :
    phase P a b j l (u*v) - phase P a b j l (u*w) =
    phase (P/V) (a * deltaCoeff V j v w) (b * deltaCoeff V l v w) j l u := by
  have hp (x : ℕ) (k : ℕ) : (P / ((u:ℝ) * x))^k = ((V/x)^k * (P/V/u)^k) := by
    rw [← mul_pow]
    congr 1
    rw [← mul_div_assoc, mul_comm (V / _), div_mul_div_cancel₀ hV.ne', div_div,
      mul_comm (u : ℝ)]
  simp only [phase, deltaCoeff, Nat.cast_mul, hp]
  ring

end Singmaster.Numeric.Bilinear
