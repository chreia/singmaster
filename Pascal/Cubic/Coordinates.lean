module

public import Pascal.Cubic.Samples

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Real Finset
set_option exponentiation.threshold 2048

def S (n x : ℝ) := n/x - 1
def Z (n m x y : ℝ) := n*y/(m*x) - 1

theorem S_eq {n x : ℝ} (hx : 0 < x) : x*(1+S n x) = n := by
  rw [S, add_sub_cancel, mul_div_cancel₀ _ hx.ne']

theorem Z_eq {n m x y : ℝ} (hm : 0 < m) (hx : 0 < x) : y*(1+S n x) = m*(1+Z n m x y) := by
  rw [S, Z]
  field_simp
  ring

theorem Z_lt {n m x y X Y : ℝ} (hn : 0 < n) (hm : 0 < m) (hx : 0 < x)
    (h : x < X) (h' : Y < y) (hy : 0 < y) : Z n m X Y < Z n m x y := by
  have hX := hx.trans h
  unfold Z
  rw [sub_lt_sub_iff_right]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h₁ := mul_lt_mul_of_pos_left h' hx
  have h₂ := mul_lt_mul_of_pos_right h hy
  have h₃ := mul_lt_mul_of_pos_left (lt_trans h₁ h₂) (show 0 < n*m by positivity)
  linarith

theorem point_bound {n m a b : ℝ} (hn : 1 ≤ n) (hm : 0 < m) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hd : n*b ≤ m*(a+2*b)) (hsmall : 2^1024*(a+b)^2 ≤ n) :
    |S n (n+a)| ≤ 1/16 ∧ |Z n m (n+a) (m-b)|^2*n ≤ 1/2^1000 := by
  have hn₀ : 0 < n := by linarith
  have hx : 0 < n+a := by positivity
  have hs : |S n (n+a)| = a/(n+a) := by
    rw [S, abs_of_nonpos (sub_nonpos.mpr ((div_le_one hx).mpr (by linarith)))]
    field_simp
    ring
  have hz : |Z n m (n+a) (m-b)| = (m*a + n*b)/(m*(n+a)) := by
    have h₁ : n*(m-b) ≤ m*(n+a) := by nlinarith
    rw [Z, abs_of_nonpos (sub_nonpos.mpr ((div_le_one (by positivity)).mpr h₁))]
    field_simp
    ring
  have hr : (2*(a+b)/n)^2*n ≤ 1/2^1000 := by
    field_simp
    linarith [sq_nonneg (a+b)]
  constructor
  · rw [hs]
    have hh : (2*(a+b)/n)^2 ≤ (1/16:ℝ)^2 :=
      (le_mul_of_one_le_right (sq_nonneg _) hn).trans (hr.trans (by norm_num))
    exact (div_le_div₀ (by positivity) (show a ≤ 2*(a+b) by linarith) hn₀
      (by linarith : n ≤ n+a)).trans
      ((sq_le_sq₀ (by positivity) (by norm_num)).mp hh)
  · rw [hz]
    have he : (m*a+n*b)/(m*(n+a)) ≤ 2*(a+b)/n := by
      rw [div_le_div_iff₀ (by positivity) hn₀]
      have hh := mul_le_mul_of_nonneg_right hd hn₀.le
      have h₁ : 0 ≤ 2*(a+b)*m*a := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) hn₀.le).trans hr

theorem z_bound {n : ℝ} (hn : 1 ≤ n) {z : Vec}
    (h : ∀ i, |z i|^2*n ≤ 1/2^1000) :
    ‖z‖ ≤ 1/2^400 ∧ ‖z‖^2*n ≤ 1/2^100 := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => |z j|) univ_nonempty
  have hh : ‖z‖ ≤ |z i| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun j => hi j (mem_univ _))
  have h' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh 2)
    (show 0 ≤ n by linarith)).trans (h i)
  refine ⟨?_, h'.trans (by norm_num)⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact (le_mul_of_one_le_right (sq_nonneg _) hn).trans (h'.trans (by norm_num))

end Singmaster.Cubic

