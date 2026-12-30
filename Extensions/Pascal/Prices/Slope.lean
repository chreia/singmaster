module

public import Pascal.Prices.Basic

/-!
# One slope for the ideal lower bound and the three terms of the test

All scalar arguments carrying a leading `l` are natural logarithms.
The cut dimensions enter through their logarithms as well.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real

def mask (n L R lD lNeg lPos : ℝ) : ℝ := L*n*lNeg + n*lD + R*n*lPos

def P (a wR ld : ℝ) : ℝ := a + wR*ld

def Z (m u₀ price s lm : ℝ) : ℝ := (m-1)*u₀ + price + s*lm

def slope (z δ W q K : ℝ) : ℝ := z + δ + W*q + K

variable {τ G c C B W K n m u₀ δ q q₀ L R lD ld lNeg lPos lm lv lb s a a₀ price
  hT hC hX hO wR wS wT r₁ r₂ r₃ : ℝ}

theorem mask_loss (lD : ℝ) (hn : 0 ≤ n) (hG : 0 < G)
    (hL : L ≤ sqrt (1+τ^2)) (hR : R ≤ sqrt (G^2+τ^2))
    (hNeg : 0 ≤ lNeg) (hPos : 0 ≤ lPos) (hbNeg : lNeg ≤ B) (hbPos : lPos ≤ G*B) :
    mask n L R lD lNeg lPos - mask n 1 G lD lNeg lPos ≤ τ^2*(n*B) := by
  have ha := mul_le_mul_of_nonneg_right (hL.trans (hypotenuse_one_le τ))
    (show 0 ≤ n*lNeg by positivity)
  have hb := mul_le_mul_of_nonneg_right (hR.trans (hypotenuse_le hG τ))
    (show 0 ≤ n*lPos by positivity)
  have hc := mul_le_mul_of_nonneg_left hbNeg (show 0 ≤ τ^2*n by positivity)
  have hd := mul_le_mul_of_nonneg_left hbPos (show 0 ≤ τ^2/(2*G)*n by positivity)
  have he : τ^2/(2*G)*n*(G*B) = τ^2*n*B/2 := by
    have hx : 2*G * (τ^2/(2*G)) = τ^2 := mul_div_cancel₀ _ (by positivity)
    linarith only [congrArg (fun x : ℝ => x*n*B) hx]
  unfold mask
  linarith only [ha,hb,hc,hd,he]

theorem lower (hR : wR ≤ W) (hq : 0 ≤ q₀) (hTriangle : s+τ^2/10 ≤ wT)
    (hm : 50*(n*B) ≤ lm) (hlm : 0 ≤ lm)
    (ha : a-a₀ ≤ τ^2*(n*B)) (htarget : 2*a₀-a+wR*(ld-q₀) ≤ hC)
    (hideal : (m-1)*u₀ + hC + wT*lm ≤ hT) :
    Z m u₀ (P a wR ld) s lm + 3*(τ^2*(n*B)) - W*q₀ ≤ hT := by
  unfold Z P
  linarith only [mul_le_mul_of_nonneg_right hR hq,
    mul_le_mul_of_nonneg_right hTriangle hlm, mul_le_mul_of_nonneg_left hm (sq_nonneg τ),
    ha, htarget, hideal]

theorem actual (hR : wR ≤ W) (hq : 0 ≤ q)
    (hp : u₀ ≤ price+wR*q) (hx : hX ≤ m*u₀+K)
    (he : s*n*(lv-lb) ≤ δ) :
    hX + s*lm + s*n*lv ≤ slope (Z m u₀ price s lm) δ W q K + s*n*lb := by
  unfold slope Z
  linarith only [mul_le_mul_of_nonneg_right hR hq, hp, hx, he]

theorem impossible (hlo : Z m u₀ price s lm + 3*δ - W*q₀ ≤ hT)
    (hhi : hT ≤ slope (Z m u₀ price s lm) δ W q K + W*log 3)
    (hsep : K + W*(q+q₀+log 3) < 2*δ) : False := by
  unfold slope at hhi
  linarith only [hlo,hhi,hsep]

theorem error (hR₀ : 1+G+τ ≤ wR) (hR : wR ≤ W) (hS : wS ≤ (2+G)+τ)
    (hG : 0 ≤ G) (ht : 0 ≤ τ) (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hdq : 0 ≤ ld+q) (hlm : 0 ≤ lm) (hm : lm ≤ 100*(n*B))
    (hc : (C+302)*τ ≤ c) (hb : lb ≤ lv) (he : (2+G)*n*(lv-lb) ≤ δ)
    (ho : hO ≤ (m-1)*u₀+K)
    (h₁ : r₁ ≤ n*(lD+lb)+(ld+q)-c*(n*B))
    (h₂ : r₂ ≤ n*lv+(ld+q))
    (h₃ : r₃ ≤ (ld+q)+(C+202)*(n*B)) :
    (r₁ + G*r₂ + τ*r₃ + n*lb + L*n*lNeg + R*n*lPos) + hO + wS*lm ≤
      slope (Z m u₀ (P (mask n L R lD lNeg lPos) wR ld) (2+G) lm) δ W q K +
        (2+G)*n*lb := by
  have h' : G*n*(lv-lb) ≤ δ :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show G ≤ 2+G by linarith) hn)
      (sub_nonneg.mpr hb)) he
  unfold slope Z P mask
  linarith only [mul_le_mul_of_nonneg_right hR₀ hdq, mul_le_mul_of_nonneg_right hR hq,
    mul_le_mul_of_nonneg_right hS hlm, mul_le_mul_of_nonneg_left hm ht,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hn hB), h', ho, h₁,
    mul_le_mul_of_nonneg_left h₂ hG, mul_le_mul_of_nonneg_left h₃ ht]

end Singmaster.Prices
