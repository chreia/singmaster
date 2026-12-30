module

public import Pascal.Numeric.FourierKernel

/-!
# Approximating the fractional part

The shorter kernel controls the jump at an integer. Away from the jump,
the long kernel averages values on a grid at the prescribed accuracy.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Fejer

open Finset Real

def smear (k : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ range k, (r / (k:ℝ)) * kernel k (x-r/k)

theorem grid_mem {k r : ℕ} (hr : r ∈ range k) :
    0 ≤ r / (k:ℝ) ∧ r / (k:ℝ) ≤ 1 := by
  have h : (r:ℝ) < k := by exact_mod_cast mem_range.mp hr
  exact ⟨by positivity, ((div_lt_one ((Nat.cast_nonneg r).trans_lt h)).mpr h).le⟩

theorem smear_mem {k : ℕ} (hk : 0 < k) (x : ℝ) :
    0 ≤ smear k x ∧ smear k x ≤ 1 := by
  constructor
  · exact sum_nonneg fun r hr => mul_nonneg (grid_mem hr).1 (kernel_nonneg _ _)
  · apply le_trans _ (partition hk x).le
    exact sum_le_sum fun r hr => mul_le_of_le_one_left (kernel_nonneg _ _) (grid_mem hr).2

theorem kernel_periodic {x y : ℝ} (h : eC x = eC y) (k : ℕ) :
    kernel k x = kernel k y := by
  simp only [kernel, series, char_mul_nat, h]

theorem boundary {l : ℕ} (hl : 0 < l) {δ x : ℝ} (hs : 2 * (l:ℝ) * δ ≤ 1)
    (hx : ¬(δ < Int.fract x ∧ Int.fract x < 1 - δ)) :
    1 ≤ 4 * kernel l x := by
  by_cases h : Int.fract x ≤ δ
  · rw [← kernel_periodic (char_fract x)]
    exact near hl hs (by rwa [abs_of_nonneg (Int.fract_nonneg x)])
  · have hz : 1 - δ ≤ Int.fract x := le_of_not_gt fun ht => hx ⟨lt_of_not_ge h, ht⟩
    have he : eC (Int.fract x - 1) = eC x := by
      simpa only [Int.cast_one, char_fract] using
        (eC_sub_intCast (Int.fract x) 1).trans (char_fract x)
    rw [← kernel_periodic he]
    exact near hl hs (by rw [abs_of_nonpos (by linarith [Int.fract_lt_one x])]; linarith)

theorem perturb {l : ℕ} (hl : 0 < l) {δ x y : ℝ} (hd : 0 < δ)
    (hs : 2 * (l:ℝ) * δ ≤ 1) (hxy : |x - y| ≤ δ) :
    |Int.fract x - Int.fract y| ≤ 2 * δ + 4 * kernel l x := by
  by_cases h : δ < Int.fract x ∧ Int.fract x < 1 - δ
  · have he : ⌊y⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      rw [abs_sub_le_iff] at hxy
      unfold Int.fract at h
      constructor <;> linarith
    unfold Int.fract
    rw [he, sub_sub_sub_cancel_right]
    linarith [kernel_nonneg l x]
  · have hb := boundary hl hs h
    rw [abs_sub_le_iff]
    constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x,
      Int.fract_nonneg y, Int.fract_lt_one y]

private theorem slice_error {k r : ℕ} (hr : r ∈ range k) {δ x : ℝ} (hd : 0 < δ)
    (hx : δ < Int.fract x ∧ Int.fract x < 1 - δ) :
    |(Int.fract x - r/(k:ℝ)) * kernel k (x-r/k)| ≤
       δ * kernel k (x-r/k) + (1/δ)^2 / (k:ℝ)^2 := by
  rw [abs_mul, abs_of_nonneg (kernel_nonneg _ _)]
  have hu : |Int.fract x - r/(k:ℝ)| ≤ 1 - δ := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [grid_mem hr]
  by_cases h : |Int.fract x - r/(k:ℝ)| ≤ δ
  · exact (mul_le_mul_of_nonneg_right h (kernel_nonneg _ _)).trans
      (le_add_of_nonneg_right (by positivity))
  · have he : eC (Int.fract x - r/(k:ℝ)) = eC (x-r/k) := by
      rw [eC_sub, char_fract, ← eC_sub]
    have ht := far (k := k) hd (lt_of_not_ge h).le hu
    rw [kernel_periodic he] at ht
    exact (mul_le_of_le_one_left (kernel_nonneg _ _) (by linarith)).trans
      (ht.trans (le_add_of_nonneg_left (mul_nonneg hd.le (kernel_nonneg _ _))))

theorem approximate {k l : ℕ} (hk : 0 < k) (hl : 0 < l) {δ : ℝ} (hd : 0 < δ)
    (hs : 2 * (l:ℝ) * δ ≤ 1) (hm : (k:ℝ) * ((1/δ)^2 / (k:ℝ)^2) ≤ δ) (x : ℝ) :
    |Int.fract x - smear k x| ≤ 2 * δ + 4 * kernel l x := by
  by_cases h : δ < Int.fract x ∧ Int.fract x < 1 - δ
  · have he : Int.fract x - smear k x =
        ∑ r ∈ range k, (Int.fract x - r/(k:ℝ)) * kernel k (x-r/k) := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, partition hk, mul_one, smear]
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s := range k) (fun _ hr => slice_error hr hd h)).trans
    rw [sum_add_distrib, ← mul_sum, partition hk, sum_const, card_range, nsmul_eq_mul]
    linarith [kernel_nonneg l x]
  · have hb := boundary hl hs h
    rw [abs_sub_le_iff]
    constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x, smear_mem hk x]

end Singmaster.Numeric.Fejer
