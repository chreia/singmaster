module

public import Pascal.Direction.EqualBounds
public import Pascal.Numeric.Nearby

/-!
# Equal displacements of two equal binomial coefficients

Pair the two ends of each list of consecutive factors. The first correction
to the squared center is then controlled by the sum of squared deviations.
In the equal displacement case the residual, multiplied by 24, is integral.
-/

@[expose] public section

namespace Singmaster.Directions

open Finset Equal

private theorem index_lower {n m c : ℕ} (hc : 0 < c) (hm : 0 < m) (hmn : m ≤ n)
    (he : (n-m+c+c).descFactorial (c+c) = (n+c).descFactorial c * m.descFactorial c) :
    3*n < 8*m := by
  have h := Numeric.Nearby.upper_strict hm (Nat.sub_le n m) (by omega) hc he
  rw [← two_mul c,pow_mul,← mul_pow] at h
  have h' : (n-m)^2 < n*m := lt_of_not_ge (fun hu => h.not_ge (Nat.pow_le_pow_left hu c))
  by_contra! hn
  have h₂ : 5*n ≤ 8*(n-m) := by omega
  nlinarith only [h',Nat.pow_le_pow_left h₂ 2,Nat.mul_le_mul_left n hn]

private theorem equal_ratio {n m c : ℕ} (hcm : c ≤ m) (hmn : m ≤ n)
    (h : n.choose m = (n+c).choose (m-c)) :
    (n-m+c+c).descFactorial (c+c) = (n+c).descFactorial c * m.descFactorial c := by
  have h₁ : n.factorial * (n+c).descFactorial c = (n+c).factorial := by
    simpa using Nat.factorial_mul_descFactorial (n:=n+c) (k:=c) (by omega)
  have h₂ : (n-m).factorial * (n-m+c+c).descFactorial (c+c) =
      (n+c-(m-c)).factorial := by
    rw [show n+c-(m-c) = n-m+c+c by omega, Nat.add_assoc]
    simpa using Nat.factorial_mul_descFactorial (n:=n-m+(c+c)) (k:=c+c) (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n.choose m * (m-c).factorial * (n-m).factorial
    from Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hmn) (Nat.factorial_pos _)) (Nat.factorial_pos _))
  calc
    _ = (n+c).factorial := by
      rw [mul_assoc,h₂,h,Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = n.choose m * m.factorial * (n-m).factorial * (n+c).descFactorial c := by
      rw [Nat.choose_mul_factorial_mul_factorial hmn,h₁]
    _ = _ := by rw [← Nat.factorial_mul_descFactorial hcm]; ring

private theorem index_upper {n m c : ℕ} (hc : 2 ≤ c)
    (hcm : c ≤ m) (hmn : m ≤ n)
    (he : (n-m+c+c).descFactorial (c+c) = (n+c).descFactorial c * m.descFactorial c) :
    65*m < 25*n+91*c := by
  have h := Numeric.Nearby.lower_strict (u:=n-m+c+c) (n:=n+c) (m:=m-c)
    (a:=c) (b:=c) (by omega) (by omega) (by omega) (by omega) (by
      rw [Nat.sub_add_cancel hcm,he])
  rw [← two_mul c,pow_mul,← mul_pow] at h
  have h' : (n+c)*(m-c) < (n-m+c+c)^2 :=
    lt_of_not_ge (fun hu => h.not_ge (Nat.pow_le_pow_left hu c))
  by_contra! hnm
  have hu : 65*(n-m+c+c) ≤ 40*n+39*c := by omega
  have hm : 25*n+26*c ≤ 65*(m-c) := by omega
  nlinarith only [h',Nat.pow_le_pow_left hu 2,Nat.mul_le_mul_left (n+c) hm,
    Nat.zero_le (n*c)]

/-- The equal displacement bound holds on the full row. -/
theorem equal_bound_choose {n m c : ℕ} (hc : 2 ≤ c) (hcm : c ≤ m) (hm : m ≤ n)
    (h : n.choose m = (n+c).choose (m-c)) : n < 6*c^2 := by
  by_contra! hn
  have he := equal_ratio hcm hm h
  have hmn := index_upper hc hcm hm he
  have hq := index_lower (by omega) (by omega) hm he
  let R := (n:ℝ)-m+c+1/2
  let S := (m:ℝ)-((c:ℝ)-1)/2
  let T := (n:ℝ)+((c:ℝ)+1)/2
  have hR := centered_product (a:=n-m+c+c) (k:=2*c) (x:=R) (by omega) (by
    unfold R
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (show m ≤ n by omega)]
    push_cast
    ring)
  have hS := centered_product (a:=m) (k:=c) (x:=S) (by omega) rfl
  have hT := centered_product (a:=n+c) (k:=c) (x:=T) (by omega) (by
    unfold T
    push_cast
    ring)
  have h₀ : (∏ i ∈ range (2*c), (R^2 - (dev (2*c) i)^2)) =
      (∏ i ∈ range c, (S^2 - (dev c i)^2)) *
      (∏ i ∈ range c, (T^2 - (dev c i)^2)) := by
    rw [hR,hS,hT,two_mul c,he,Nat.cast_mul,mul_pow,mul_comm]
  have hnr : 6*(c:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hcr : 2 ≤ (c:ℝ) := by exact_mod_cast hc
  have hqr : 3*(n:ℝ) < 8*m := by exact_mod_cast hq
  have hmr : 65*(m:ℝ) < 25*(n:ℝ)+91*(c:ℝ) := by exact_mod_cast hmn
  have hz := residual_of_products hcr hnr
    (show 7*(n:ℝ)/20 ≤ S by
      unfold S
      linarith only [hqr,hnr,sq_nonneg ((c:ℝ)-2),hcr])
    (show (n:ℝ) ≤ T by unfold T; linarith only [hcr])
    (by unfold T; linarith only [hnr,hcr,sq_nonneg ((c:ℝ)-2)])
    (show R = T-S+1/2 by unfold R S T; ring)
    (by unfold R; linarith only [hmr,hnr,sq_nonneg ((c:ℝ)-13/6)]) h₀
  let z : ℤ := 6*(2*(n:ℤ)-2*m+2*c+1)^2 - 6*(2*(m:ℤ)-c+1)*(2*(n:ℤ)+c+1) -
      (5*(c:ℤ)^2+1)
  have hz' : (z:ℝ) = 24*((R^2-S*T)-(4*(c:ℝ)^2-1)/12+3*(((c:ℝ)^2-1)/24)) := by
    unfold z R S T
    push_cast
    ring
  obtain ⟨hl,hu⟩ := hz
  rw [← hz'] at hl hu
  have hl' : 0 < z := by exact_mod_cast hl
  have hu' : z < 1 := by exact_mod_cast hu
  omega

/-- Two left-half occurrences separated by (c, -c), with c at least two,
have smaller row strictly below 6c². -/
theorem equal_bound_six {t n m c : ℕ} (hc : 2 ≤ c) (h₁ : Left t n m)
    (h₂ : Left t (n+c) (m-c)) : n < 6*c^2 :=
  equal_bound_choose hc (by have := h₂.1.1; omega) h₁.1.2.1.le
    (h₁.1.2.2.trans h₂.1.2.2.symm)

theorem equal_bound {t n m c : ℕ} (hc : 2 ≤ c) (h₁ : Left t n m)
    (h₂ : Left t (n+c) (m-c)) : n < 30*c^2 :=
  (equal_bound_six hc h₁ h₂).trans_le (Nat.mul_le_mul_right _ (by decide))

end Singmaster.Directions
