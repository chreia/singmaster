module

public import Pascal.Direction.EqualCompare

/-!
# The arithmetic interval for an equal displacement

For the three centers R, S, T the difference D = R² - S T determines
3 - (T/S + S/T) exactly. This term fixes the sign of the residual after
the two second moments are subtracted.
-/

@[expose] public section
noncomputable section
namespace Singmaster.Directions.Equal

open Finset

variable {n c R S T D W a g A B : ℝ}

private theorem ratio_bounds (hn : 24 ≤ n)
    (hs : 7*n/20 ≤ S) (ht : n ≤ T) (ht' : T ≤ 17*n/16)
    (hr : R = T-S+1/2) (hr₀ : 0 < R) (hd : D = R^2-S*T)
    (hw : W = T/S+S/T) (hg : n*(g-1)=3/8) (hd₀ : 0 ≤ D) (hu : D ≤ n/16) :
    g*W < 3 ∧ n*(3-W) ≤ 2 := by
  have hn₀ : 0 < n := by linarith only [hn]
  have hs₀ : 0 < S := by linarith only [hs,hn₀]
  have ht₀ : 0 < T := hn₀.trans_le ht
  have hst := mul_pos hs₀ ht₀
  have hs' : S ≤ 13*n/30 := by
    by_contra! h
    have hr' : R ≤ 13*n/20 := by linarith only [hr,h,ht',hn]
    have hi := mul_le_mul h.le ht hn₀.le hs₀.le
    linarith only [hi,hd,hd₀,pow_le_pow_left₀ hr₀.le hr' 2,sq_pos_of_pos hn₀]
  have he : (3-W)*(S*T) = T-S+1/4-D := by
    rw [hw,hd,hr]
    field_simp
    ring
  have hb : 9/8 < n*(3-W) := by
    apply (mul_lt_mul_iff_left₀ hst).mp
    rw [mul_assoc,he]
    have hv : T/2 ≤ T-S+1/4-D := by linarith only [ht,hs',hu,hn]
    linarith only [mul_le_mul_of_nonneg_left hv hn₀.le,
      mul_le_mul_of_nonneg_right hs' ht₀.le,mul_pos hn₀ ht₀]
  constructor
  · have hW : W < 3 := by
      apply (mul_lt_mul_iff_right₀ hn₀).mp
      linarith only [hb]
    apply (mul_lt_mul_iff_right₀ hn₀).mp
    have hw' := congrArg (fun z : ℝ => z*W) hg
    linarith only [hb,hw',hW]
  · apply (mul_le_mul_iff_left₀ hst).mp
    rw [mul_assoc,he]
    have hv : T-S+1/4-D ≤ 7*T/10 := by linarith only [ht',hs,hn,hd₀]
    linarith only [mul_le_mul_of_nonneg_left hv hn₀.le,
      mul_le_mul_of_nonneg_right hs ht₀.le]

private theorem residual (hn : 24 ≤ n) (hc : 2 ≤ c) (h : 6*c^2 ≤ n)
    (hs : 7*n/20 ≤ S) (ht : n ≤ T) (ht' : T ≤ 17*n/16)
    (hr : R = T-S+1/2) (hr' : 3*n/5 ≤ R) (hd : D = R^2-S*T) (hw : W = T/S+S/T)
    (ha : n*(a-1)=1/2) (hg : n*(g-1)=3/8) (hA : A = (4*c^2-1)/12)
    (hB : B = (c^2-1)/24) (h₁ : D ≤ a*A-B*W) (h₂ : A-g*(B*W) ≤ D) :
    0 < 24*(D-A+3*B) ∧ 24*(D-A+3*B) < 1 := by
  have hn₀ : 0 < n := by linarith only [hn]
  have hs₀ : 0 < S := by linarith only [hs,hn₀]
  have ht₀ : 0 < T := hn₀.trans_le ht
  have hr₀ : 0 < R := by linarith only [hr',hn₀]
  have hw₀ : 0 < W := by rw [hw]; positivity
  have hw' : W ≤ 4 := by
    have hv : T/S ≤ 7/2 := (div_le_iff₀ hs₀).mpr (by linarith only [hs,ht',hn])
    have hi : S/T ≤ 1/2 := (div_le_iff₀ ht₀).mpr (by linarith only [hr,hr',ht',ht,hn])
    linarith only [hv,hi,hw]
  have hc' := pow_le_pow_left₀ (by norm_num) hc 2
  have hA₀ : 0 < A := by linarith only [hA,hc']
  have hB₀ : 0 < B := by linarith only [hB,hc']
  have hG : g ≤ 2 := by
    apply (mul_le_mul_iff_right₀ hn₀).mp
    linarith only [hg,hn]
  have hF : a ≤ 9/8 := by
    apply (mul_le_mul_iff_right₀ hn₀).mp
    linarith only [ha,hn]
  have hu : D ≤ n/16 := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hF hA₀.le,mul_pos hB₀ hw₀,hA,h]
  have hl : 0 ≤ D := by
    have hv := mul_le_mul hG hw' hw₀.le (by norm_num)
    linarith only [h₂,mul_le_mul_of_nonneg_right hv hB₀.le,hA,hB]
  obtain ⟨hw₁,hw₂⟩ := ratio_bounds hn hs ht ht' hr hr₀ hd hw hg hl hu
  constructor
  · linarith only [h₂,mul_lt_mul_of_pos_right hw₁ hB₀]
  · apply (mul_lt_mul_iff_right₀ hn₀).mp
    have he := congrArg (fun z : ℝ => z*A) ha
    linarith only [mul_le_mul_of_nonneg_left h₁ hn₀.le,he,
      mul_le_mul_of_nonneg_right hw₂ hB₀.le,hA,hB,h]

private theorem relative {x y r : ℝ} (hn : 0 < n) (hg : n*(g-1)=r)
    (h : (n+r)*x ≤ r*y) : g*x ≤ (g-1)*y := by
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [h,congrArg (fun z : ℝ => z*x) hg,congrArg (fun z : ℝ => z*y) hg]

theorem residual_of_products {k : ℕ}
    (hc : 2 ≤ (k:ℝ)) (h : 6*(k:ℝ)^2 ≤ n)
    (hs : 7*n/20 ≤ S) (ht : n ≤ T) (ht' : T ≤ 17*n/16)
    (hr : R = T-S+1/2) (hr' : 3*n/5 ≤ R)
    (he : (∏ i ∈ range (2*k), (R^2 - (dev (2*k) i)^2)) =
      (∏ i ∈ range k, (S^2 - (dev k i)^2)) *
      (∏ i ∈ range k, (T^2 - (dev k i)^2))) :
    let z := 24*((R^2-S*T)-(4*(k:ℝ)^2-1)/12+3*(((k:ℝ)^2-1)/24))
    0 < z ∧ z < 1 := by
  have hn : 24 ≤ n := by linarith only [h,pow_le_pow_left₀ (by norm_num) hc 2]
  have hn₀ : 0 < n := by linarith only [hn]
  have hs₀ : 0 < S := by linarith only [hs,hn₀]
  have ht₀ : 0 < T := hn₀.trans_le ht
  have hr₀ : 0 < R := by linarith only [hr',hn₀]
  let a : ℝ := 1+1/(2*n)
  let g : ℝ := 1+3/(8*n)
  have ha : n*(a-1)=1/2 := by unfold a; field_simp; ring
  have hg : n*(g-1)=3/8 := by unfold g; field_simp; ring
  have ha₀ : 0 < a := by unfold a; positivity
  have hg₀ : 0 < g := by unfold g; positivity
  have hb : (n+1/2)*(k:ℝ)^2 ≤ 7*n^2/40 := by
    have hv := mul_le_mul_of_nonneg_left h (show 0 ≤ n+1/2 by positivity)
    linarith only [hv,mul_le_mul_of_nonneg_left hn hn₀.le,hn₀]
  have hb' : (n+3/8)*((k:ℝ)^2/4) ≤ 7*n^2/160 := by
    linarith only [hb,sq_nonneg (k:ℝ)]
  have hR := relative hn₀ ha (x := (k:ℝ)^2) (y := R^2) (by
    linarith only [hb,pow_le_pow_left₀ (by positivity) hr' 2,sq_nonneg n])
  have hS := relative hn₀ hg (x := (k:ℝ)^2/4) (y := S^2) (by
    linarith only [hb',pow_le_pow_left₀ (by positivity) hs 2,sq_nonneg n])
  have hT := relative hn₀ hg (x := (k:ℝ)^2/4) (y := T^2) (by
    linarith only [hb',pow_le_pow_left₀ hn₀.le ht 2,sq_nonneg n])
  have hk : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith only [hc])
  obtain ⟨hu,hl⟩ := compare_products hk hr₀ hs₀ ht₀ ha₀ hg₀ hR hS hT he
  refine residual hn hc h hs ht ht' hr hr' rfl rfl ha hg rfl rfl ?_ ?_
  · linarith only [hu]
  · linarith only [hl]

end Singmaster.Directions.Equal
