module

public import Pascal.Cubic.Entropy
public import Pascal.Cubic.Obstruction

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Real
set_option exponentiation.threshold 2048

def Model (D : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (t : ℝ), |t| ≤ 1/2 → (N:ℝ) = D + D*t →
    correction N - correction D = series c t

theorem correction_sample {D : ℕ} {c : ℕ → ℝ} (hc : Bdd c) (h : Model D c)
    {z s : Vec} (hz : ‖z‖ ≤ 1/256) (hs : ‖s‖ ≤ 1/16)
    (i : Idx) {N : ℕ} (he : (N:ℝ)*(1+s i) = D*(1+z i)) :
    correction N - correction D = series c (arg z s) i := by
  have ha := (arg_bound hz hs).trans (by norm_num : (1:ℝ)/4 ≤ 1/2)
  rw [series_apply hc ha]
  refine h _ _ ((norm_le_pi_norm _ _).trans ha) ?_
  have h₀ := (norm_le_pi_norm s i).trans hs
  rw [Real.norm_eq_abs] at h₀
  have h₁ : 0 < 1+s i := by linarith [(abs_le.mp h₀).1]
  simp only [arg, Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.one_apply]
  field_simp
  linarith

theorem tail_sample {n m : ℕ} (hm : m < n)
    {z s : Vec} (hz : ‖z‖ ≤ 1/256) (hs : ‖s‖ ≤ 1/16) (C : Curve)
    (hC : C.r = (m:ℝ)/(n-m:ℝ))
    (hc₁ : Model n C.c₁) (hc₂ : Model m C.c₂) (hc₃ : Model (n-m) C.c₃)
    (i : Idx) {x y : ℕ} (hy : y < x) (he : x.choose y = n.choose m)
    (hx : (x:ℝ)*(1+s i) = n) (hy' : (y:ℝ)*(1+s i) = m*(1+z i)) :
    H x y - H n m + C.tail z s i = 0 := by
  have h₁ := correction_sample C.hc₁ hc₁ (z:=0) (by simp) hs i (N:=x) (by simpa using hx)
  have h₂ := correction_sample C.hc₂ hc₂ hz hs i hy'
  have h₃ := correction_sample C.hc₃ hc₃ (C.neg_r hz) hs i (N:=x-y) (by
    rw [Nat.cast_sub hy.le, Nat.cast_sub hm.le, sub_mul, hx, hy', Pi.smul_apply, smul_eq_mul, hC]
    have hd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
    field_simp
    ring)
  have h := log_equal hm.le hy.le he
  rw [h₁, h₂, h₃] at h
  exact h

theorem out_sample {z s : Vec} (hz : ‖z‖ ≤ 1/256) (C : Curve) (i : Idx) :
    C.out z s i = mainTerm C.r (z i) + C.h * ((1+s i)*C.tail z s i) := by
  simp only [Curve.out, Curve.err, mainTerm, Pi.add_apply, Pi.mul_apply,
    Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
    series_apply (coeff_bdd C.hr C.hr') (hz.trans (by norm_num : (1:ℝ)/256 ≤ 1/2))]

structure Samples (n m : ℕ) where
  x : Idx → ℕ
  y : Idx → ℕ
  z : Vec
  s : Vec
  hx : ∀ i, (x i:ℝ)*(1+s i) = n
  hy : ∀ i, (y i:ℝ)*(1+s i) = m*(1+z i)
  hy₀ : ∀ i, 0 < y i
  hyx : ∀ i, y i < x i
  he : ∀ i, (x i).choose (y i) = n.choose m
  hinj : Function.Injective z
  hz : ‖z‖ ≤ 1/2^400
  hε : ‖z‖^2*n ≤ 1/2^100
  hs : ‖s‖ ≤ 1/16


theorem Samples.false {n m : ℕ} (S : Samples n m)
    (hm₀ : (2:ℝ)^400 ≤ m) (h : 2*m ≤ n) : False := by
  have hm : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm₀
  have hl : 2*(m:ℝ) ≤ n := by exact_mod_cast h
  have hmn : m < n := by exact_mod_cast (show (m:ℝ) < n by linarith)
  have hmp : 0 < m := by exact_mod_cast hm
  have hr : 0 < (m:ℝ)/(n-m:ℝ) := div_pos hm (by linarith)
  have hr' : (m:ℝ)/(n-m:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have ha := A_ge hm hl
  have hp : 0 < A n m := by linarith
  obtain ⟨c₁,hc₁,H₁⟩ := correction_series (hmp.trans hmn)
  obtain ⟨c₂,hc₂,H₂⟩ := correction_series hmp
  obtain ⟨c₃,hc₃,H₃⟩ := correction_series (Nat.sub_pos_of_lt hmn)
  let C : Curve := {
    r := (m:ℝ)/(n-m:ℝ)
    hr := hr.le
    hr' := hr'
    θ := B n m / A n m
    hθ := by
      rw [abs_of_nonneg (div_nonneg (B_nonneg hm hl) hp.le), div_le_one hp]
      linarith [A_lower hm hl]
    η := (1+(m:ℝ)/(n-m:ℝ))/A n m
    hη := by rw [abs_of_pos (by positivity), div_le_iff₀ hp]; linarith
    h := 1/((1+(m:ℝ)/(n-m:ℝ))*m)
    hh := by
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (hm₀.trans
        (le_mul_of_one_le_left hm.le (by linarith)))
    c₁, c₂, c₃, hc₁, hc₂, hc₃ }
  have hz := S.hz.trans (show (1:ℝ)/2^400 ≤ 1/256 by norm_num)
  have he : S.s = C.step S.z S.s := by
    ext i
    change S.s i = C.θ * S.z i + C.η * C.out S.z S.s i
    rw [out_sample hz]
    have h₀ := (norm_le_pi_norm S.s i).trans S.hs
    rw [Real.norm_eq_abs] at h₀
    exact H_relation hm hl (by exact_mod_cast S.hy₀ i) (by exact_mod_cast S.hyx i)
      (show C.r = _ by rfl)
      ((norm_le_pi_norm S.z i).trans (hz.trans (by norm_num)))
      (by linarith [(abs_le.mp h₀).1]) (S.hx i) (S.hy i)
      (tail_sample hmn hz S.hs C rfl H₁ H₂ H₃ i (S.hyx i) (S.he i) (S.hx i) (S.hy i))
  have hη : C.η ≠ 0 := by
    change (1+(m:ℝ)/(n-m:ℝ))/A n m ≠ 0
    positivity
  refine obstruction C hη hm (by exact_mod_cast hmn.le) S.hinj S.hz S.hε S.hs he
    (x:=fun i => S.x i) (y:=fun i => S.y i) ?_ ?_ ?_ ?_ ?_
  · exact fun i => ⟨(S.x i:ℤ), by simp⟩
  · exact fun i => ⟨(S.y i:ℤ), by simp⟩
  · intro i
    exact_mod_cast (lt_trans (S.hy₀ i) (S.hyx i)).ne'
  · ext i
    simpa using S.hx i
  · ext i
    exact S.hy i

end Singmaster.Cubic

