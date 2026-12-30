module

public import Pascal.Numeric.CarryIdentity
public import Pascal.Numeric.Window

/-!
# Cancellation for the harmonics of one factorial digit

At the first power one subtracts the test frequency from the harmonic.
At larger powers the window separates the amplitudes even after multiplying
by any harmonic in the Fourier approximation.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Carry

open Real

variable {T C X j x y : ℕ} {P : ℝ} {u : Fin 6 → ℕ} {a b : ℝ} {h : ℤ}
  (w : Window T P C X u) (s : Scale T P) (pc : PrimeCancel T P)

def Far (T : ℕ) (P : ℝ) (x y : ℕ) : Prop := D T P ≤ ((x:ℝ)-y)/P

private theorem harmonic_le (hh : h.natAbs < freq T) : |(h:ℝ)| ≤ (freq T:ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast hh.le

private theorem harmonic_ge (hh : h ≠ 0) : (1:ℝ) ≤ |(h:ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hh

private theorem scaled_digit (hp : 0 < P) (x j n : ℕ) :
    ((x:ℝ)/P^j) * (P/n)^j = digit x j n := by
  unfold digit
  rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]

include s in
theorem positive : 0 < P := zero_lt_one.trans s.pos

include s in
private theorem freq_ge : 1 ≤ (freq T:ℝ) := by
  have hh := s.large
  have : 1 ≤ T := by omega
  exact_mod_cast (Nat.one_le_pow 12 T this)

include w in
theorem index_le (hj : j ≤ J C) : 1000*j ≤ T := by
  have := w.cpos
  have := w.rate
  unfold J at hj
  omega

include w s

private theorem root_le : P^(4/(T:ℝ)) ≤ D T P :=
  (le_mul_of_one_le_left (by have := positive s; positivity) (freq_ge s)).trans w.margin

private theorem first_ge (i : Fin 6) : D T P ≤ (u i:ℝ)/P :=
  w.first.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (w.low i)) (positive s).le)

private theorem upper (i : Fin 6) (j : ℕ) : (u i:ℝ)/P^j ≤ (X:ℝ)^C :=
  (div_le_self (by positivity) (one_le_pow₀ s.pos.le)).trans (by exact_mod_cast w.high i)

omit s in
private theorem limit_upper :
    (freq T:ℝ) * (X:ℝ)^C * 2 ≤ P^((T:ℝ)/1000) := by
  rw [mul_comm _ 2, ← mul_assoc]
  exact w.limit

private theorem first_upper (i : Fin 6) : (u i:ℝ)/P ≤ (freq T:ℝ)*(X:ℝ)^C :=
  (show (u i:ℝ)/P ≤ (X:ℝ)^C from by simpa using upper w s i 1).trans
    (le_mul_of_one_le_left (by positivity) (freq_ge s))

private theorem harmonic_upper (i : Fin 6) (j : ℕ) (hh : h.natAbs < freq T) :
    |(h:ℝ) * ((u i:ℝ)/P^j)| ≤ (freq T:ℝ)*(X:ℝ)^C := by
  have hp := positive s
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (u i:ℝ)/P^j by positivity)]
  exact mul_le_mul (harmonic_le hh) (upper w s _ _) (by positivity) (by positivity)

omit w in
private theorem small_other (h : |b| * P^(4/(T:ℝ)) ≤ |a|) :
    |b| ≤ |a| * P^(-4/(T:ℝ)) := by
  have hp := positive s
  rw [neg_div, Real.rpow_neg hp.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr h

omit w in
private theorem single (pc : PrimeCancel T P) (hj : 1 ≤ j) (hL : 1000*j ≤ T)
    (ha : D T P ≤ |a|) (hl : P^(4/(T:ℝ)) ≤ D T P) (hh : |a| ≤ P^((T:ℝ)/1000)) :
    ‖avg P (fun n => eC (a * (P/n)^j))‖ ≤ eps T := by
  have he := pc (a := a) (b := 0) hj hj hL hL (hl.trans ha) hh
    (small_other s (by simp))
  simpa [phase] using he

include pc

theorem digit_uniform (i : Fin 6) (hj : 1 ≤ j) (hJ : j ≤ J C)
    (ha : D T P ≤ (u i:ℝ)/P^j) : Uniform T P (digit (u i) j) := by
  intro h hn hh
  have hp := positive s
  have h₀ : D T P ≤ |(h:ℝ) * ((u i:ℝ)/P^j)| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (u i:ℝ)/P^j by positivity)]
    exact ha.trans (le_mul_of_one_le_left (by positivity) (harmonic_ge hn))
  have h₁ := harmonic_upper w s i j hh
  have h₂ := limit_upper w
  have he := single s pc hj (index_le w hJ) h₀ (root_le w s)
    (show |(h:ℝ)*((u i:ℝ)/P^j)| ≤ P^((T:ℝ)/1000) by
      linarith only [h₁,h₂,abs_nonneg ((h:ℝ)*((u i:ℝ)/P^j))])
  simp only [mul_assoc, scaled_digit hp] at he
  exact he

theorem first_uniform (i : Fin 6) : Uniform T P (digit (u i) 1) :=
  digit_uniform w s pc i le_rfl (by unfold J; omega) (by simpa using first_ge w s i)

theorem cross_first (i k : Fin 6) (hfar : Far T P (u i) (u k)) (h : ℤ)
    (hh : h.natAbs < freq T) : Cross T P (digit (u i) 1) (digit (u k) 1) h := by
  have hp := positive s
  let x : ℝ := (u i:ℝ)/P^1
  let y : ℝ := (u k:ℝ)/P^1
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : D T P ≤ y := by simpa [y] using first_ge w s k
  have hz : D T P ≤ x-y := by simpa [x,y,Far,sub_div] using hfar
  have hlo : D T P ≤ |(h:ℝ)*x-y| := by
    rcases le_or_gt h 0 with hn | hn
    · have hn' : (h:ℝ) ≤ 0 := by exact_mod_cast hn
      linarith only [hy, mul_nonpos_of_nonpos_of_nonneg hn' hx, neg_le_abs ((h:ℝ)*x-y)]
    · have hn' : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
      linarith only [hz, le_mul_of_one_le_left hx hn', le_abs_self ((h:ℝ)*x-y)]
  have hup : |(h:ℝ)*x-y| ≤ P^((T:ℝ)/1000) := by
    have h₁ : |y| ≤ (freq T:ℝ)*(X:ℝ)^C := by
      rw [abs_of_nonneg (by unfold y; positivity : 0 ≤ y)]
      simpa [y] using first_upper w s k
    have h₂ : |(h:ℝ)*x| ≤ (freq T:ℝ)*(X:ℝ)^C := harmonic_upper w s i 1 hh
    linarith only [h₁,h₂,limit_upper w,abs_sub ((h:ℝ)*x) y]
  have he := single s pc (j := 1) le_rfl (index_le w (by unfold J; omega)) hlo (root_le w s) hup
  unfold x y at he
  simp only [sub_mul, mul_assoc, scaled_digit hp] at he
  exact he


private theorem two_powers (hj : 2 ≤ j) (hJ : j ≤ J C)
    (ha : |a| ≤ (freq T:ℝ)*(X:ℝ)^C)
    (hb : |b| ≤ (freq T:ℝ)*(X:ℝ)^C) (hb' : D T P ≤ |b|)
    (hs : |a| * P^(4/(T:ℝ)) ≤ |b| ∨ |b| * P^(4/(T:ℝ)) ≤ |a|) :
    ‖avg P (fun n => eC (phase P a b j 1 n))‖ ≤ eps T := by
  have h₁ := index_le w (j := 1) (by unfold J; omega)
  have h₂ := index_le w hJ
  have h₃ := limit_upper w
  have hh := root_le w s
  rcases hs with hs | hs
  · have hup : |b| ≤ P^((T:ℝ)/1000) := by linarith only [hb,h₃,abs_nonneg b]
    have he := pc (a := b) (b := a) le_rfl (by omega) h₁ h₂ (hh.trans hb') hup
      (small_other s hs)
    simpa only [phase, add_comm] using he
  · have hlo : P^(4/(T:ℝ)) ≤ |a| := by
      have hm : 1 ≤ |b| := w.large.le.trans hb'
      have hp := positive s
      exact (le_mul_of_one_le_left (by positivity) hm).trans hs
    have hup : |a| ≤ P^((T:ℝ)/1000) := by linarith only [ha,h₃,abs_nonneg a]
    exact pc (by omega) le_rfl h₂ h₁ hlo hup (small_other s hs)

theorem cross_higher (i k : Fin 6) (hj : 2 ≤ j) (hJ : j ≤ J C) (h : ℤ)
    (hh : h.natAbs < freq T) : Cross T P (digit (u i) j) (digit (u k) 1) h := by
  have hp := positive s
  let x : ℝ := (u i:ℝ)/P^j
  let y : ℝ := (u k:ℝ)/P^1
  let R := P^(4/(T:ℝ))
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hr : 0 < R := by unfold R; positivity
  have hl : D T P ≤ y := by simpa [y] using first_ge w s k
  have hu : y ≤ (freq T:ℝ)*(X:ℝ)^C := by simpa [y] using first_upper w s k
  have hlo : D T P ≤ |-y| := by rwa [abs_neg, abs_of_nonneg hy]
  have hup : |-y| ≤ (freq T:ℝ)*(X:ℝ)^C := by rwa [abs_neg, abs_of_nonneg hy]
  have hs : |(h:ℝ) * x| * R ≤ |-y| ∨ |-y| * R ≤ |(h:ℝ)*x| := by
    rw [abs_mul, abs_of_nonneg hx, abs_neg, abs_of_nonneg hy]
    by_cases h₀ : h = 0
    · left
      simpa [h₀] using hy
    have hw : x * D T P ≤ y ∨ y * D T P ≤ x := by
      simpa only [x,y,pow_one] using w.ratio i k j hj hJ
    rcases hw with he | he
    · left
      rw [mul_comm _ x, mul_assoc]
      have hb : |(h:ℝ)| * R ≤ D T P :=
        (mul_le_mul_of_nonneg_right (harmonic_le hh) hr.le).trans w.margin
      exact (mul_le_mul_of_nonneg_left hb hx).trans he
    · right
      exact ((mul_le_mul_of_nonneg_left (root_le w s) hy).trans he).trans
        (le_mul_of_one_le_left hx (harmonic_ge h₀))
  have he := two_powers w s pc hj hJ (harmonic_upper w s i j hh) hup hlo hs
  unfold y at he
  simp only [phase, mul_assoc, neg_mul, scaled_digit hp, ← sub_eq_add_neg] at he
  exact he

end Singmaster.Numeric.Carry
