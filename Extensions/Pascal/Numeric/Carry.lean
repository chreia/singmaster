module

public import Pascal.Numeric.CarrySeries

/-!
# A gap bound from one prime interval

A large difference of the lower indices singles out the smaller one in
the factorial identity. When that difference is small the two lower
indices cancel, and the smaller complementary index serves instead.
-/

@[expose] public section
noncomputable section
namespace Singmaster.Numeric

namespace Carry

open Real

variable {T C X t n m N M x y u v : ℕ} {P : ℝ}

theorem Far.mono (h : Far T P x y) (hp : 0 < P) (he : x+v ≤ u+y) : Far T P u v := by
  apply h.trans
  apply div_le_div_of_nonneg_right _ hp.le
  have h₁ : (x:ℝ) + v ≤ (u:ℝ) + y := by exact_mod_cast he
  linarith only [h₁]

private theorem unique_lower {a b c d e f : ℂ} {R : ℝ}
    (h : a+b-c=d+e-f) (hd : 10*R < ‖d‖) (ha : ‖a‖ ≤ 2*R) (hb : ‖b‖ ≤ 2*R)
    (hc : ‖c‖ ≤ 2*R) (he : ‖e‖ ≤ 2*R) (hf : ‖f‖ ≤ 2*R) : False := by
  have hd' : d = a+b-c+f-e := by rw [h]; ring
  rw [hd'] at hd
  linarith only [hd,ha,hb,hc,he,hf,norm_add_le a b,norm_sub_le (a+b) c,
    norm_add_le (a+b-c) f,norm_sub_le (a+b-c+f) e]

private theorem unique_complement {a b c d e f : ℂ} {R : ℝ}
    (h : a+b-c=d+e-f) (hb : 10*R < ‖b‖) (ha : ‖a-d‖ ≤ 3*R)
    (hc : ‖c‖ ≤ 2*R) (he : ‖e‖ ≤ 2*R) (hf : ‖f‖ ≤ 2*R) : False := by
  have hb' : b = e-f+c-(a-d) := by
    calc
      b = a+b-c+c-a := by ring
      _ = _ := by rw [h]; ring
  rw [hb'] at hb
  linarith only [ha,hb,hc,he,hf,norm_sub_le e f,norm_add_le (e-f) c,
    norm_sub_le (e-f+c) (a-d),norm_nonneg c]

variable (h₁ : Left t N M) (h₂ : Left t n m) (hm : M < m)
    (w : Window T P C X (entries N M n m)) (s : Scale T P)
    (pc : PrimeCancel T P) (f : Fourier T P)

include w

private theorem small_gap (hp : 0 < P) (hyx : y ≤ x)
    (he : |(x:ℝ)-y|/P ≤ 1/D T P) : (x-y)^50 < X := by
  have hd := w.large
  have hs : 1 / D T P < 1 := (div_lt_one (zero_lt_one.trans hd)).mpr hd
  have hl : (x:ℝ) - y < P :=
    (le_abs_self _).trans_lt ((div_lt_one hp).mp (he.trans_lt hs))
  have hg : ((x-y:ℕ):ℝ)^50 < (X:ℝ) := by
    apply lt_of_lt_of_le _ w.power
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    rwa [Nat.cast_sub hyx]
  exact_mod_cast hg

private theorem identify (h₁ : Left t N M) (h₂ : Left t n m) (hp : 0 < P) (W : ℕ → ℝ) :
    series P (J C) W m + series P (J C) W (n-m) - series P (J C) W n =
    series P (J C) W M + series P (J C) W (N-M) - series P (J C) W N := by
  have hN : N ≤ X^C := w.high 2
  have hn : n ≤ X^C := w.high 5
  exact series_identity h₁ h₂ W ((show (N:ℝ) ≤ (X:ℝ)^C by exact_mod_cast hN).trans_lt w.tail)
    ((show (n:ℝ) ≤ (X:ℝ)^C by exact_mod_cast hn).trans_lt w.tail) hp

include s h₁ h₂ hm pc f

theorem lower_close : |(m:ℝ)-M|/P ≤ 1/D T P := by
  have hp := positive s
  have hmn := h₂.2
  have hnN := row_le h₁ h₂ hm
  rcases w.gap 0 3 with he|he
  · exact he
  change D T P ≤ |(m:ℝ)-M|/P at he
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm.le))] at he
  have hfar : Far T P m M := he
  exact (unique_lower (identify w h₁ h₂ hp (digit M 1))
    (series_large w s pc f 3)
    (series_far w s pc f 0 3 hfar)
    (series_far w s pc f 1 3 (hfar.mono hp (show m+M ≤ n-m+M by omega)))
    (series_far w s pc f 5 3 (hfar.mono hp (show m+M ≤ n+M by omega)))
    (series_far w s pc f 4 3 (hfar.mono hp (show m+M ≤ N-M+M by omega)))
    (series_far w s pc f 2 3 (hfar.mono hp (show m+M ≤ N+M by omega)))).elim

theorem complementary_close : |((N-M:ℕ):ℝ)-(n-m:ℕ)|/P ≤ 1/D T P := by
  have hp := positive s
  have hmn := h₂.2
  have hnN := row_le h₁ h₂ hm
  have hxy : n-m ≤ N-M := by omega
  rcases w.gap 4 1 with he|he
  · exact he
  change D T P ≤ |((N-M:ℕ):ℝ)-(n-m:ℕ)|/P at he
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hxy))] at he
  have hfar : Far T P X 0 := by simpa [Far] using w.first
  have hXM : X ≤ M := w.low 3
  exact (unique_complement (identify w h₁ h₂ hp (digit (n-m) 1))
    (series_large w s pc f 1)
    (series_close w s pc f 0 3 1 (lower_close h₁ h₂ hm w s pc f))
    (series_far w s pc f 5 1 (hfar.mono hp (show X+(n-m) ≤ n+0 by omega)))
    (series_far w s pc f 4 1 he)
    (series_far w s pc f 2 1 (hfar.mono hp (show X+(n-m) ≤ N+0 by omega)))).elim

end Carry

/-- The window base may be smaller than the least lower index. -/
theorem gap_of_window_smaller {T C X t n m N M : ℕ} {P : ℝ}
    (h₁ : Left t N M) (h₂ : Left t n m) (hm : M < m)
    (w : Window T P C X (entries N M n m)) (s : Scale T P) (pc : PrimeCancel T P)
    (f : Fourier T P) : (N-n+(m-M))^50 < X := by
  have hnN := Carry.row_le h₁ h₂ hm
  have hmn := h₂.2
  rw [show N-n+(m-M) = N-M-(n-m) by omega]
  exact Carry.small_gap w (Carry.positive s) (by omega)
    (Carry.complementary_close h₁ h₂ hm w s pc f)

theorem gap_of_window {T C t n m N M : ℕ} {P : ℝ}
    (h₁ : Left t N M) (h₂ : Left t n m) (hm : M < m)
    (w : Window T P C M (entries N M n m)) (s : Scale T P) (pc : PrimeCancel T P)
    (f : Fourier T P) : (N-n+(m-M))^50 < M :=
  gap_of_window_smaller h₁ h₂ hm w s pc f

end Singmaster.Numeric
