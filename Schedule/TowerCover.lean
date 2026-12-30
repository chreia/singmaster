module

public import Pascal.Uniform
public import Mathlib.NumberTheory.Chebyshev

/-!
# A common multiple for a window of consecutive factors
-/

@[expose] public section

namespace Singmaster.Overlap

open Finset

/-- The largest of at least e carries occurs at a place r ≥ e. -/
theorem hit_of_choose {p e n k : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : k ≤ n)
    (h : p^e ∣ n.choose k) : ∃ i < k, p^e ∣ n-i := by
  by_cases he : e = 0
  · exact ⟨0,hk,by simp [he]⟩
  let b := Nat.log p n + 1
  let A := (Ico 1 b).filter (fun r => p^r ≤ k % (p^r) + (n-k) % (p^r))
  have hA : e ≤ A.card := by
    have h' := (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hn)).mp h
    rw [Nat.factorization_choose hp hn (show Nat.log p n < b by exact Nat.lt_succ_self _)] at h'
    exact h'
  obtain ⟨r,hr,her⟩ : ∃ r ∈ A, e ≤ r := by
    by_contra! hh
    have hsub : A ⊆ Ico 1 e := by
      intro r hr
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hr).1).1,hh r hr⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    omega
  have hd := (mem_filter.mp hr).2
  have hq : 0 < p^r := Nat.pow_pos hp.pos
  have hlt := Nat.mod_lt k hq
  have hlt' := Nat.mod_lt (n-k) hq
  have heq : n % (p^r) = k % (p^r) + (n-k) % (p^r) - p^r := by
    conv_lhs => rw [← Nat.add_sub_of_le hn, Nat.add_mod]
    rw [Nat.mod_eq_sub_mod hd, Nat.mod_eq_of_lt (by omega)]
  have hle := Nat.mod_le k (p^r)
  exact ⟨n % (p^r),by omega,(Nat.pow_dvd_pow p her).trans (Nat.dvd_sub_mod n)⟩

theorem log_four : 1 ≤ Real.log 4 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num at h ⊢
  linarith

theorem lcm_le (n : ℕ) : n.lcmUpto ≤ 1024^n := by
  have hd : (0:ℝ) < n.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos n
  have h : Real.log n.lcmUpto ≤ Real.log ((1024:ℝ)^n) := by
    rw [← Chebyshev.psi_eq_log_lcmUpto, Real.log_pow,
      show (1024:ℝ) = 4^5 by norm_num, Real.log_pow]
    apply (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)).trans
    rw [mul_comm _ (n:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    norm_num
    linarith [log_four]
  exact_mod_cast (Real.log_le_log_iff hd (by positivity)).mp h

theorem factorial_lower (n : ℕ) : n^n ≤ 4^n*n.factorial := by
  have h : Real.exp n ≤ (4:ℝ)^n := by
    rw [← Real.exp_log (by positivity : (0:ℝ) < 4^n), Real.log_pow]
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_right (Nat.cast_nonneg _) log_four)
  have hd : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact_mod_cast (div_le_iff₀ hd).mp ((Real.pow_div_factorial_le_exp n (Nat.cast_nonneg _) n).trans h)

variable {n N i j u v t p q X D R : ℕ}

/-- A controlled multiple of every one of X, X-1, ..., X-D+1. -/
def atom (X D : ℕ) := D.lcmUpto * X.choose D

theorem atom_pos (h : D ≤ X) : 0 < atom X D :=
  Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos h)

theorem atom_dvd (h : D ≤ X) (hv : v < D) : X-v ∣ atom X D := by
  have he := Chebyshev.mul_choose_dvd_lcmUpto (Nat.sub_pos_of_lt hv).ne' (Nat.sub_le D v)
  rw [Nat.choose_symm hv.le] at he
  apply dvd_trans _ (Nat.mul_dvd_mul_right he (X.choose D))
  have h₁ : X-v ∣ (X-v).choose (D-v) * (D-v) := by
    have hk := Nat.add_one_mul_choose_eq (X-v-1) (D-v-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ X-v),
      Nat.sub_add_cancel (by omega : 1 ≤ D-v)] at hk
    rw [← hk]
    exact dvd_mul_right _ _
  rw [mul_comm _ (X.choose D), ← mul_assoc, mul_comm _ (D-v), mul_assoc,
    Nat.choose_mul hv.le]
  apply dvd_trans h₁
  exact ⟨X.choose v, by ac_rfl⟩

theorem atom_bound (h : 4096*X ≤ R*D) (hd : 0 < D) : atom X D ≤ R^D := by
  have h₁ : D^D * X.choose D ≤ (4*X)^D := by
    apply (Nat.mul_le_mul_right _ (factorial_lower D)).trans
    rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hd : 0 < D^D)
  rw [atom, mul_left_comm]
  apply (Nat.mul_le_mul (lcm_le D) h₁).trans
  rw [← Nat.mul_pow, ← Nat.mul_pow, ← mul_assoc, mul_comm D R]
  exact Nat.pow_le_pow_left h _

def weight (Y D : ℕ) := ∏ u ∈ range D, atom (Y+u) D

theorem weight_pos (hY : D ≤ X) : 0 < weight X D :=
  Finset.prod_pos fun _ _ => atom_pos (hY.trans (Nat.le_add_right _ _))

theorem weight_bound (h : 4096*(X+D) ≤ R*D) (hd : 0 < D) :
    weight X D ≤ R^(D*D) := by
  rw [weight, Nat.pow_mul]
  refine (Finset.prod_le_prod (s := range D) (f := fun u => atom (X+u) D) (g := fun _ => R^D) ?_).trans ?_
  · intro u hu
    exact atom_bound ((Nat.mul_le_mul_left _ (Nat.add_le_add_left (mem_range.mp hu).le X)).trans h) hd
  · rw [prod_const, card_range]

end Singmaster.Overlap
