module

public import Pascal.Displacement.Centers
public import Pascal.Products.WeightedHeight

/-!
# Powers of the target divisor

The lower bound W ≥ y^(a+b) absorbs the fourfold enlargement of a row
argument once y ≥ 4^r. The remaining exponent comparison is integral.
-/

@[expose] public section

namespace Singmaster.Displacement

open Products

variable {a b x y e r s w : ℕ}

namespace Frame

variable (f : Frame a b x e r) (h : Directions.Shift a b x y)

include f in
theorem extra_le : (r+1)*e ≤ 2*(a+b) := by
  have hr : r+1 ≤ 2*(r-2) := by have := f.large; omega
  linarith only [Nat.mul_le_mul_right e hr,f.extra]

include f h

theorem slope : (4*y)^(r*(a+b)) ≤ W a b y ^ (r+1) := by
  have hp : (4*y)^r ≤ y^(r+1) := by
    rw [mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ (f.far.trans h.range.2)
  rw [pow_mul]
  apply (Nat.pow_le_pow_left hp _).trans
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left (W_lower _ _ _) _

theorem transfer {u v : ℕ} (hu : (r+1)*u ≤ r*(a+b)*v) :
    (4*y)^u ≤ W a b y ^ v := by
  have hy : 0 < y := (Nat.zero_lt_of_lt h.range.1).trans_le h.range.2
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero r)).mp
  rw [← pow_mul,mul_comm u,pow_right_comm (W a b y)]
  apply (Nat.pow_le_pow_right (Nat.mul_pos (by decide) hy) hu).trans
  rw [pow_mul _ _ v]
  exact Nat.pow_le_pow_left (f.slope h) _

theorem short (hs : 7*s ≤ r) :
    (4*y)^((e+1)*s) ≤ W a b y ∧ ((4*y)^(3*e))^s ≤ W a b y := by
  have h₁ := f.extra_le
  have h₂ : r+1 ≤ 2*(a+b) := by have := f.large; have := f.long; omega
  have h₃ := Nat.mul_le_mul_right (a+b) hs
  rw [← pow_mul]
  have hrow : (r+1)*((e+1)*s) ≤ r*(a+b)*1 := by
    have hv : (r+1)*(e+1) ≤ 7*(a+b) := by linarith only [h₁,h₂,Nat.zero_le (a+b)]
    linarith only [Nat.mul_le_mul_right s hv,h₃]
  have hquot : (r+1)*(3*e*s) ≤ r*(a+b)*1 := by
    linarith only [Nat.mul_le_mul_right s h₁,h₃,Nat.zero_le ((a+b)*s)]
  simpa only [pow_one] using And.intro (f.transfer h hrow) (f.transfer h hquot)

theorem full (hs : 7*s ≤ r) (hw : 6*w ≤ r) :
    (4*y)^((a+b+3*e)*s) ≤ W a b y ^ (s+1) ∧
    ((4*y)^(3*e))^(w*s) ≤ W a b y ^ (s+1) := by
  rw [← pow_mul (4*y) (3*e)]
  constructor
  · apply f.transfer h
    linarith only [Nat.mul_le_mul_right s f.extra_le,Nat.mul_le_mul_right (a+b) hs]
  · apply f.transfer h
    linarith only [Nat.mul_le_mul_right (w*s) f.extra_le,
      Nat.mul_le_mul_right ((a+b)*s) hw,Nat.zero_le (r*(a+b))]

end Frame

theorem target_short (h : Directions.Shift a b x y) (f : Frame a b x e r)
    (hs : 7*s ≤ r) (i : Fin (e+1) × Fin (e+1)) :
    CoordinateBound (weights4 (e+1) (e+1) 1) (scale4 (e+1) (e+1) 1 * s)
      (W a b y) ((target a b x y e).point i) := by
  obtain ⟨hx,hy,hu,hv⟩ := target_bounds h f.le f.ample f.positive i
  obtain ⟨hr,hq⟩ := f.short h hs
  apply coordinateBound_four ((Nat.pow_le_pow_left hx _).trans hr) ((Nat.pow_le_pow_left hy _).trans hr)
  · rw [Nat.one_mul]
    exact (Nat.pow_le_pow_left hu _).trans hq
  · rw [Nat.one_mul]
    exact (Nat.pow_le_pow_left hv _).trans hq

theorem target_full (h : Directions.Shift a b x y) (f : Frame a b x e r)
    (hs : 7*s ≤ r) (hw : 6*w ≤ r) (i : Fin (e+1) × Fin (e+1)) :
    CoordinateBound (weights4 (a+b+3*e) (a+b+3*e) w) (scale4 (a+b+3*e) (a+b+3*e) w * s)
      (W a b y ^ (s+1)) ((target a b x y e).point i) := by
  obtain ⟨hx,hy,hu,hv⟩ := target_bounds h f.le f.ample f.positive i
  obtain ⟨hr,hq⟩ := f.full h hs hw
  exact coordinateBound_four ((Nat.pow_le_pow_left hx _).trans hr) ((Nat.pow_le_pow_left hy _).trans hr)
    ((Nat.pow_le_pow_left hu _).trans hq) ((Nat.pow_le_pow_left hv _).trans hq)

theorem target_coordinate (h : Directions.Shift a b x y) (f : Frame a b x e r)
    (hs : 7*s ≤ r) (i : Fin (e+1) × Fin (e+1)) (j : Fin 4) :
    (((ordinary ℤ (target a b x y e)).point i j).natAbs+1)^s ≤ W a b y := by
  obtain ⟨hx,hy,hu,hv⟩ := target_bounds h f.le f.ample f.positive i
  obtain ⟨hr,hq⟩ := f.short h hs
  have hpow := (Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0 < 4)
    ((Nat.zero_lt_of_lt h.range.1).trans_le h.range.2))
    (Nat.le_mul_of_pos_left s (Nat.succ_pos e))).trans hr
  rw [ordinary_point,Int.natAbs_natCast]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact (Nat.pow_le_pow_left hx _).trans hpow
  · exact (Nat.pow_le_pow_left hy _).trans hpow
  · exact (Nat.pow_le_pow_left hu _).trans hq
  · exact (Nat.pow_le_pow_left hv _).trans hq

end Singmaster.Displacement
