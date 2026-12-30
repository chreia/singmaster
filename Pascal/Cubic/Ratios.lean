module

public import Pascal.Cubic.LogSeries
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Real

theorem log_ratio {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (he : A*C = B*D) : log B - log A = log ((C:ℝ)/D) := by
  have h := congrArg (fun n : ℕ => log n) he
  simp only [Nat.cast_mul] at h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  rw [log_div (by positivity) (by positivity)]
  linarith

theorem vertical {n m k : ℕ} (h : m < n) (hk : k ≤ m) (a : ℕ) :
    log ((n+a).choose k) - log (n.choose k) ≤ a*(m:ℝ)/(n-m:ℝ) := by
  have hp : 0 < (n:ℝ) - m := sub_pos.mpr (by exact_mod_cast h)
  induction a with
  | zero => simp
  | succ a ih =>
    have h₀ : k ≤ n+a := by omega
    have h₁ : 0 < n+a+1-k := by omega
    have he : log ((n+a+1).choose k) - log ((n+a).choose k) ≤ (m:ℝ)/(n-m:ℝ) := by
      rw [log_ratio (Nat.choose_pos h₀) (Nat.choose_pos (by omega)) (Nat.succ_pos _) h₁
        (Nat.choose_mul_succ_eq _ _)]
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [show ((n+a+1:ℕ):ℝ)/(n+a+1-k:ℕ) - 1 = (k:ℝ)/(n+a+1-k:ℕ) by
        field_simp; rw [Nat.cast_sub (by omega)]; ring]
      apply div_le_div₀ (by positivity) (by exact_mod_cast hk) hp
      rw [Nat.cast_sub (by omega), Nat.cast_succ, Nat.cast_add]
      have hk' : (k:ℝ) ≤ m := by exact_mod_cast hk
      linarith [(Nat.cast_nonneg (α:=ℝ) a)]
    rw [← Nat.add_assoc, Nat.cast_succ]
    rw [add_mul, add_div, one_mul]
    exact le_trans (by ring_nf; exact le_refl _) (add_le_add ih he)

theorem horizontal {n m : ℕ} (h : m < n) {b : ℕ} (hb : b ≤ m) :
    b * (1 - (m:ℝ)/(n-m:ℝ)) ≤ log (n.choose m) - log (n.choose (m-b)) := by
  have hp : 0 < (n:ℝ) - m := sub_pos.mpr (by exact_mod_cast h)
  induction b with
  | zero => simp
  | succ b ih =>
    let k := m-(b+1)
    have hk : k+1 = m-b := by unfold k; omega
    have hk' : k+1 ≤ m := by omega
    have h₁ : 0 < n-k := by omega
    have he : 1 - (m:ℝ)/(n-m:ℝ) ≤ log (n.choose (m-b)) - log (n.choose k) := by
      rw [← hk, log_ratio (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
        h₁ (Nat.succ_pos _) (Nat.choose_succ_right_eq n k).symm]
      refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      refine sub_le_sub le_rfl (div_le_div₀ (by positivity) (by exact_mod_cast hk') hp ?_)
      rw [Nat.cast_sub (by omega)]
      exact sub_le_sub le_rfl (by exact_mod_cast (show k ≤ m by omega))
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add (ih (by omega)) he).trans (le_of_eq (by unfold k; ring))

theorem displacement {n m a b : ℕ} (hm : m < n) (hb : b ≤ m)
    (he : (n+a).choose (m-b) = n.choose m) : (n:ℝ) * b ≤ m * (a + 2*(b:ℝ)) := by
  have hp : 0 < (n:ℝ) - m := sub_pos.mpr (by exact_mod_cast hm)
  have hv := vertical hm (Nat.sub_le m b) a
  rw [he] at hv
  have h := (horizontal hm hb).trans hv
  field_simp at h
  linarith



theorem ordered_choose {n m N M : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hMN : 2*M ≤ N)
    (hn : n < N) (he : n.choose m = N.choose M) : M < m := by
  by_contra! h
  have hi : n.choose m < (n+1).choose m := by
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.choose_succ_succ]
      exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  have h₂ : N.choose m ≤ N.choose M := by
    have hall : ∀ k : ℕ, m ≤ k → 2*k ≤ N → N.choose m ≤ N.choose k := by
      intro k hk
      induction hk with
      | refl => exact fun _ => le_rfl
      | @step k _ ih =>
        intro h₀
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact hall M h hMN
  exact (hi.trans_le ((Nat.choose_le_choose _ hn).trans h₂)).ne he

theorem positive_col {n m a b : ℕ} (hm : 0 < m) (hh : m < n)
    (he : (n+a).choose (m-b) = n.choose m) : 0 < m-b := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, Nat.choose_zero_right] at he
  rcases Nat.choose_eq_one_iff.mp he.symm with h'|h' <;> omega

end Singmaster.Cubic

