module

public import Schedule.ExplicitSchedule

/-!
# Upper bounds for natural expressions with binary exponents
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Products

def L (x n k : ℕ) := n ≤ x^k

variable {x y a b i j : ℕ} [hx : Fact (1000000000 ≤ x)]

include hx in
theorem x2 : 2 ≤ x := Nat.le_trans (by decide : 2 ≤ 1000000000) hx.out

include hx in
theorem x0 : 0 < x := Nat.lt_of_lt_of_le (by decide : 0 < 2) x2

theorem lit (x a : ℕ) [h : Fact (1000000000 ≤ x)] (ha : a ≤ 1000000000) : L x a 1 := by
  rw [L, Nat.pow_one]
  exact ha.trans h.out

theorem large (x : ℕ) [h : Fact (1000000000 ≤ x)] (i : ℕ) (hi : 1 ≤ i) :
    Fact (1000000000 ≤ 2^(x^i)) := by
  have hx : x ≤ x^i := by
    simpa using Nat.pow_le_pow_right (x0 (x := x)) hi
  exact ⟨h.out.trans (hx.trans Nat.lt_two_pow_self.le)⟩

namespace L

omit hx in
theorem below (h : L x b i) (hb : a ≤ b) : L x a i := hb.trans h

include hx in
theorem up (h : L x a i) (j : ℕ) (hi : i ≤ j) : L x a j :=
  Nat.le_trans h (Nat.pow_le_pow_right x0 hi)

omit hx in
theorem prod (h : L x a i) (k : L x b j) : L x (a*b) (i+j) := by
  rw [L, Nat.pow_add]
  exact Nat.mul_le_mul h k

omit hx in
theorem power (h : L x a i) (j : ℕ) : L x (a^j) (i*j) := by
  rw [L, Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

include hx in
theorem join (h : L x a i) (k : L x b j) : L x (max a b) (max i j) :=
  max_le (h.up _ (le_max_left _ _)) (k.up _ (le_max_right _ _))

include hx in
theorem plus (h : L x a i) (k : L x b j) : L x (a+b) (max i j+1) := by
  rw [L, Nat.pow_succ]
  refine (Nat.add_le_add (h.up _ (le_max_left i j)) (k.up _ (le_max_right i j))).trans ?_
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ x2

omit hx in
theorem clog (h : L x a i) : L x (Nat.clog 4 a) i :=
  h.below (Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 4)).le)

omit hx in
theorem plain (h : L x (4^a) i) : L x a i :=
  h.below (Nat.lt_pow_self (by decide : 1 < 4)).le

include hx in
theorem rounded (h : L x a i) : L x (4^Nat.clog 4 a) (1+i) := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · rw [Nat.clog_zero_right, Nat.pow_zero]
    exact Nat.one_le_pow _ _ x0
  have he : 4^Nat.clog 4 a ≤ 4*a := by
    have hk : Nat.clog 4 a ≤ (Nat.clog 4 a - 1) + 1 := by omega
    apply (Nat.pow_le_pow_right (by decide : 0 < 4) hk).trans
    rw [Nat.pow_add_one']
    apply Nat.mul_le_mul_left
    rcases Nat.eq_or_lt_of_le (show 1 ≤ a from ha) with h1|h1
    · subst a
      simp
    exact (Nat.pow_pred_clog_lt_self 4 h1).le
  exact ((lit x 4 (by decide)).prod h).below he

include hx in
theorem logbits (h : L x a i) : L x (bits a) (max i 1 + 1) := by
  have hlog : Nat.log2 a ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · decide
    exact Nat.lt_two_pow_self.le.trans ((Nat.le_log2 ha.ne').mp le_rfl)
  exact (h.below hlog).plus (lit x 1 (by decide))

include hx in
theorem powBits (h : L x a i) : L x (4^bits a) ((1 + max i 1)*2) := by
  have he : 2^bits a ≤ 2 * max a 1 := by
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · decide
    rw [bits, Nat.pow_add_one']
    exact Nat.mul_le_mul_left _ (((Nat.le_log2 ha.ne').mp le_rfl).trans (le_max_left _ _))
  rw [show 4 = 2^2 by decide, Nat.pow_right_comm]
  exact (((lit x 2 (by decide)).prod (h.join (lit x 1 (by decide)))).below he).power 2

omit hx in
theorem lift (h : L x a i) (hxy : x ≤ y) : L y a i := Nat.le_trans h (Nat.pow_le_pow_left hxy _)

omit hx in
theorem exp (h : L x a i) : L (2^(x^i)) (2^a) 1 := by
  rw [L, Nat.pow_one]
  exact Nat.pow_le_pow_right (by decide) h

include hx in
theorem expAt (h : L x a i) (j : ℕ) (hi : i ≤ j) : L (2^(x^j)) (2^a) 1 :=
  (h.up j hi).exp

include hx in
theorem fourAt (h : L x a i) (j : ℕ) (hi : 1+i ≤ j) : L (2^(x^j)) (4^a) 1 := by
  rw [show 4 = 2^2 by decide, ← Nat.pow_mul]
  exact ((lit x 2 (by decide)).prod h).expAt j hi

include hx in
theorem liftAt (h : L x a i) (j : ℕ) (hi : i ≤ j) : L (2^(x^j)) a 1 :=
  (h.expAt j hi).below Nat.lt_two_pow_self.le

include hx in
theorem smallBits (h : L (2^(x^i)) a j) (hj : j ≤ 1000000000) :
    L x (bits a) (max (i+1) 1 + 1) := by
  have h₂ : a ≤ 2^(x^i*j) := by rw [Nat.pow_mul]; exact h
  have hlog : Nat.log2 a ≤ x^i*j := by
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · exact Nat.zero_le _
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (((Nat.le_log2 ha.ne').mp le_rfl).trans h₂)
  have hi : L x (x^i) i := le_rfl
  exact ((hi.prod (lit x j hj)).below hlog).plus (lit x 1 (by decide))

end L

end Singmaster.Numerals.Tower
