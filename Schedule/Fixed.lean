module

public import Schedule.Effective

/-! # The sparse cutoff

The word has length `2^(300 * 2^306)`. The largest component of the
cutoff comes from squaring the helper height. Keeping the base-two
exponent symbolic bounds every component by `2^(1203 * 2^306)`. -/
@[expose] public section
namespace Singmaster.Numerals.Direct
open Products Effective Prices Packet Hermite Final Decoder Pair Contact.Elimination

/-- The ordinary parameters for the compressed contact budget. -/
def plan : Plan :=
  ⟨2299, 32070, 137321, 80, 11, 6, 2^168+2^85, 150*2^306,
    word (4 * 4^80) (Prices.budget 69), by decide, by decide, by decide, by decide, by decide⟩

/-- Record an upper bound by its base-two exponent. -/
private def Bits (n i : ℕ) := n ≤ 2^i

namespace Bits
variable {a b i j : ℕ}

private theorem lit (a : ℕ) : Bits a a := Nat.lt_two_pow_self.le

private theorem four (i : ℕ) : Bits (4^i) (2*i) :=
  Nat.le_of_eq (Nat.pow_mul 2 2 i).symm

private theorem mul (x : Bits a i) (y : Bits b j) : Bits (a*b) (i+j) :=
  (Nat.mul_le_mul x y).trans_eq (Nat.pow_add _ _ _).symm

private theorem pow (x : Bits a i) (j : ℕ) : Bits (a^j) (i*j) :=
  (Nat.pow_le_pow_left x j).trans_eq (Nat.pow_mul _ _ _).symm

private theorem up (x : Bits a i) (hi : i ≤ j) : Bits a j :=
  Nat.le_trans x (Nat.pow_le_pow_right (by decide) hi)

private theorem join (x : Bits a i) (y : Bits b j) : Bits (max a b) (max i j) :=
  max_le (x.up (le_max_left _ _)) (y.up (le_max_right _ _))

private theorem add (x : Bits a i) (y : Bits b j) : Bits (a+b) (max i j+1) := by
  have h := x.join y
  unfold Bits
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)

private theorem threshold (x : Bits a i) : Bits (expThreshold a) (5+i*2) :=
  (lit 5).mul (x.pow 2)

end Bits

open Bits

/-- Keep the plan abstract so that reductions stop at its projections. -/
structure Fixed (s : Plan) : Prop where
  D : s.D = 2299
  C : s.C = 32070
  e : s.e = 137321
  n : s.n = 80
  j : s.j = 11
  d : s.d = 6
  v : s.v = 2^168+2^85
  R : s.R = 150*2^306
  m : s.m = word (4 * 4^80) (Prices.budget 69)

theorem fixed : Fixed plan := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Fixed

variable {s : Plan} (h : Fixed s)
include h

omit h in
private theorem radius_le (s : Plan) : s.r ≤ max (8*s.a+2) (8*s.e+2) := by
  unfold Plan.r
  exact max_le_max (by omega) (by omega)

private theorem radius : Bits s.r (2^169+2^87) := by
  apply Nat.le_trans (radius_le s)
  have ha := (lit 900).join ((lit (6*s.D)).join (four s.v))
  exact (((lit 8).mul ha).add (lit 2) |>.join (lit (8*s.e+2))).up (j:=(2^169+2^87)) (by
    rw [h.D,h.v,h.e]
    decide +kernel)

private theorem ratio : Bits s.ratio (2^170+2^90) := by
  have hs := (lit 65536).mul ((h.radius.add (lit 1)).pow 2)
  have x := ((lit (s.D+s.C+3)).mul (four s.n)).mul (four s.j)
  exact ((hs.mul ((lit s.e).pow 2)).mul (x.pow 4)).up (by
    rw [h.D,h.C,h.e,h.n,h.j]
    decide +kernel)

private theorem wordSize : Bits s.m (300*2^306) := by
  rw [h.m, ← h.n]
  have hm : Bits (word s.channels (Prices.budget 69)) (100*(s.channels*Prices.budget 69)) := le_rfl
  exact hm.up (by rw [Plan.channels,Plan.blocks,h.n]; decide +kernel)

theorem floor (hA : contactBudget ≤ 684) :
    nativeFloor s 69 15 ≤ 2^(1203*2^306) := by
  have h₁ := (lit 250000).mul (lit 684)
  have hi := four s.inner
  have h₂ := (lit 2).mul h.radius
  have hh := (((lit 100).mul h.wordSize).mul (lit (s.D+s.C+12))).join hi
  have hp := (lit (2*12+2)).mul ((lit (4*s.e)).mul hh)
  have h₃ := (lit 5).mul (((lit 2).mul hp).pow 2)
  have ht := ((lit 12).mul hi).threshold
  have hw := (lit 400).mul (h.wordSize.add (lit 1))
  have h₄ := (lit 24).join ((four (s.n+s.j+1)).join (hi.join
    (h.ratio.join ((lit (expThreshold 84)).join (ht.join hw)))))
  have h₅ := (lit (32*s.channelCost)).join
    (four (max (69+15+3+s.v+2*s.R) (aperture (69+15)+2*s.packetIndex)))
  have hf := (lit 9).mul ((h.wordSize.mul (lit (s.siteRate 18+1))).add
    ((lit 3).mul (h.wordSize.pow 2)))
  have h₆ := (lit 24).join (((lit 160).mul hf).join (lit (16*(2*(s.D+s.C+2)+2)+1)))
  unfold nativeFloor
  refine max_le ?_ (max_le ?_ ?_)
  · exact (lit 1000).up (by decide +kernel)
  · exact (Nat.mul_le_mul_left _ hA).trans (h₁.up (by decide +kernel))
  exact (h₂.join (h₃.join (h₄.join (h₅.join h₆)))).up (by
    unfold Plan.siteRate Plan.channels Plan.channelCost Plan.P Plan.blocks Plan.packetIndex Plan.inner
    rw [h.D,h.C,h.e,h.n,h.j,h.v,h.R]
    decide +kernel)

omit h in
private theorem liftCost {k a n : ℕ} (hh : k+a ≤ 2*n) :
    k * 2^a ≤ 4^n := by
  rw [show 4=2^2 by decide, ← Nat.pow_mul]
  exact ((Nat.mul_le_mul_right (2^a) (Nat.lt_two_pow_self.le : k ≤ 2^k)).trans_eq
    (Nat.pow_add 2 k a).symm).trans (Nat.pow_le_pow_right (by decide) hh)

theorem cost : 400 * transportCost s.channelCost 69 15 ≤ 4^s.v := by
  rw [transportCost, ← Nat.mul_assoc]
  apply liftCost
  rw [Plan.channelCost,Plan.P,h.j,h.C,h.v]
  decide +kernel

theorem words : s.m ≤ 4^s.R := by
  rw [show 4=2^2 by decide, ← Nat.pow_mul]
  exact h.wordSize.up (by rw [h.R]; decide +kernel)

omit h in
theorem log_of_bits {n i j : ℕ} (hn : 0 < n) (he : n ≤ 2^i)
    (hi : 47*i ≤ 60*j) : Real.log n ≤ (j:ℝ) := by
  have h : n ≤ (2:ℕ)^i := he
  have hi' : 47*(i:ℝ) ≤ 60*j := by exact_mod_cast hi
  apply (Real.log_le_log (by positivity) (show (n:ℝ) ≤ 2^i by exact_mod_cast h)).trans
  rw [Real.log_pow]
  have h₂ : Real.log 2 ≤ 47/60 := by
    rw [show (2:ℝ) = (4/3)*(5/4)*(6/5) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (4/3:ℝ)),
      Real.log_le_sub_one_of_pos (by norm_num : 0 < (5/4:ℝ)),
      Real.log_le_sub_one_of_pos (by norm_num : 0 < (6/5:ℝ))]
  exact (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg i)).trans (by linarith)

theorem logarithm : Real.log s.ratio ≤ ((7*2^167 : ℕ) : ℝ) :=
  log_of_bits (i:=2^170+2^90) s.ratio_pos h.ratio (by decide +kernel)

end Fixed

end Singmaster.Numerals.Direct
