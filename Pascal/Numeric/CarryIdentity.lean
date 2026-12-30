module

public import Pascal.Numeric.API
public import Pascal.Basic
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The factorial carry identity tested against a common frequency

The identity is exact on every prime of the band. Summing over the
powers and over the primes in either order gives the same test.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Numeric.Carry

open Finset Real

variable {p n m N M t L : ℕ} {P : ℝ}

def digit (x j p : ℕ) : ℝ := (x:ℝ) / p^j

def series (P : ℝ) (L : ℕ) (W : ℕ → ℝ) (x : ℕ) : ℂ :=
  ∑ j ∈ Ico 1 (L+1), test P (digit x j) W

theorem digit_fract (x j p : ℕ) :
    Int.fract (digit x j p) = digit x j p - ((x / p^j : ℕ) : ℝ) := by
  unfold Int.fract digit
  rw [← Nat.cast_pow, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv]
  push_cast
  rfl

private theorem carry_value (hp : p.Prime) (h : Left t n m) (hl : Nat.log p n < L+1) :
    (∑ j ∈ Ico 1 (L+1), Int.fract (digit m j p)) +
    (∑ j ∈ Ico 1 (L+1), Int.fract (digit (n-m) j p)) -
    (∑ j ∈ Ico 1 (L+1), Int.fract (digit n j p)) = (t.factorization p : ℝ) := by
  have hm := h.1.2.1.le
  have he : t.factorization p + m.factorial.factorization p + (n-m).factorial.factorization p =
      n.factorial.factorization p := by
    have he' := Nat.choose_mul_factorial_mul_factorial hm
    rw [h.1.2.2] at he'
    have ht : 0 < t := h.1.2.2 ▸ Nat.choose_pos hm
    have hh := congrArg (fun x : ℕ => x.factorization p) he'
    simp only [Nat.factorization_mul (by positivity : t * m.factorial ≠ 0)
      (Nat.factorial_ne_zero _), Nat.factorization_mul ht.ne' (Nat.factorial_ne_zero _),
      Finsupp.add_apply] at hh
    exact hh
  rw [Nat.factorization_factorial hp hl,
    Nat.factorization_factorial hp ((Nat.log_mono_right hm).trans_lt hl),
    Nat.factorization_factorial hp ((Nat.log_mono_right (Nat.sub_le n m)).trans_lt hl)] at he
  have her := congrArg (fun a : ℕ => (a:ℝ)) he
  push_cast at her
  have hd : ∑ j ∈ Ico 1 (L+1), digit n j p =
      (∑ j ∈ Ico 1 (L+1), digit m j p) + (∑ j ∈ Ico 1 (L+1), digit (n-m) j p) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    unfold digit
    rw [Nat.cast_sub hm]
    ring
  simp only [digit_fract, sum_sub_distrib]
  linarith only [her,hd]

theorem mem_prime {p : ℕ} (hp : p ∈ primes P) : p.Prime :=
  (mem_filter.mp hp).2

theorem band_lt {p : ℕ} (hp : p ∈ primes P) : P < (p : ℝ) :=
  Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hp).1).1

private theorem series_eq (P : ℝ) (L : ℕ) (W : ℕ → ℝ) (x : ℕ) :
    series P L W x = avg P (fun p =>
      ((∑ j ∈ Ico 1 (L+1), Int.fract (digit x j p) : ℝ) : ℂ) * eC (-W p)) := by
  unfold series test avg
  simp only [div_eq_mul_inv, ← sum_mul, Complex.ofReal_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [← mul_sum, ← sum_mul]

theorem series_identity (h₁ : Left t N M) (h₂ : Left t n m) (W : ℕ → ℝ)
    (hN : (N:ℝ) < P^L) (hn : (n:ℝ) < P^L) (hP : 0 < P) :
    series P L W m + series P L W (n-m) - series P L W n =
    series P L W M + series P L W (N-M) - series P L W N := by
  have bound {p x : ℕ} (hp : p ∈ primes P) (hx : (x:ℝ) < P^L) :
      Nat.log p x < L+1 := by
    apply Nat.lt_succ_of_le
    have hi : x < p^L := by
      have he := hx.trans_le (pow_le_pow_left₀ hP.le (band_lt hp).le L)
      exact_mod_cast he
    by_cases hh : x = 0
    · simp [hh]
    exact (Nat.log_lt_of_lt_pow hh hi).le
  simp only [series_eq, avg, div_eq_mul_inv, ← add_mul, ← sub_mul, ← sum_add_distrib,
    ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  have he := (carry_value (mem_prime hp) h₂ (bound hp hn)).trans
    (carry_value (mem_prime hp) h₁ (bound hp hN)).symm
  have hh := congrArg (fun x : ℝ => (x : ℂ)) he
  simp only [Complex.ofReal_add, Complex.ofReal_sub] at hh
  simp only [← mul_add, ← mul_sub, ← add_mul, ← sub_mul]
  rw [hh]

theorem row_le (h₁ : Left t N M) (h₂ : Left t n m) (hm : M < m) : n ≤ N := by
  have hi (a b : ℕ) (ha : a ≤ b) (hb : 2*b ≤ n) : n.choose a ≤ n.choose b := by
    induction b, ha using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_contra! hn
  have hq : (N+1).choose M ≤ t :=
    ((Nat.choose_le_choose M hn).trans (hi M m hm.le h₂.2)).trans_eq h₂.1.2.2
  rw [Nat.choose_succ_left _ _ h₁.1.1,h₁.1.2.2] at hq
  have hp := h₁.1.2.1
  have : 0 < N.choose (M-1) := Nat.choose_pos (by omega)
  omega

theorem test_tiny {B : ℝ} {x j : ℕ} (W : ℕ → ℝ) (hP : 0 < P)
    (he : (x:ℝ) / P^j ≤ B) :
    ‖test P (digit x j) W‖ ≤ B := by
  have hb : 0 ≤ B := le_trans (by positivity) he
  have logpos (p : ℕ) (hp : p ∈ primes P) : 0 ≤ log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (mem_prime hp).one_lt.le)
  have hwt : 0 ≤ weight P := sum_nonneg logpos
  unfold test avg
  rw [norm_div, Complex.norm_of_nonneg hwt]
  rcases hwt.eq_or_lt with hw|hw
  · rw [← hw, div_zero]
    exact hb
  apply (div_le_iff₀ hw).mpr
  rw [mul_comm B]
  unfold weight
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro p hp
  rw [norm_mul, norm_mul, norm_eC, mul_one, Complex.norm_of_nonneg (logpos _ hp),
    Complex.norm_of_nonneg (Int.fract_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (logpos _ hp)
  have ha : 0 ≤ digit x j p := by unfold digit; positivity
  have hf : 0 ≤ (⌊digit x j p⌋ : ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr ha)
  exact (show Int.fract (digit x j p) ≤ digit x j p from sub_le_self _ hf).trans
    ((div_le_div_of_nonneg_left (by positivity) (pow_pos hP j)
      (pow_le_pow_left₀ hP.le (band_lt hp).le j)).trans he)

end Singmaster.Numeric.Carry
