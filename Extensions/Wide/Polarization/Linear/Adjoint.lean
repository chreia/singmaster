module

public import Wide.Polarization.Linear.Operators

/-!
# The positive pairing on a monomial box

The ratio of successive monomial weights is the coefficient of lowering.
This makes raising and lowering adjoint for every integral linear form.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open Finset MvPolynomial
open scoped Classical

variable {ι σ : Type} {q : ℕ}

/-- Squared length in a single coordinate. -/
def scale (q : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ((n+1 : ℕ) : ℝ) * ((q : ℝ) - (n+1 : ℕ)) * scale q n

theorem scale_pos {n : ℕ} (h : n < q) : 0 < scale q n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    have h₁ : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    have h₂ : ((n+1 : ℕ) : ℝ) < q := by exact_mod_cast h
    exact mul_pos (mul_pos h₁ (sub_pos.mpr h₂)) (ih (by omega))

variable [Fintype σ]

def wt (q : ℕ) (d : σ →₀ ℕ) : ℝ := ∏ b, scale q (d b)

theorem wt_pos (d : Box σ q) : 0 < wt q d.val :=
  Finset.prod_induction _ (fun r : ℝ => 0 < r) (fun _ _ => mul_pos) one_pos
    (fun b _ => scale_pos (d.property b))

theorem wt_raise (d : σ →₀ ℕ) (b : σ) :
    wt q (d + Finsupp.single b 1) =
      ((d b+1 : ℕ) : ℝ) * ((q : ℝ) - (d b+1 : ℕ)) * wt q d := by
  unfold wt
  rw [← univ.prod_erase_mul _ (mem_univ b), ← univ.prod_erase_mul (fun a => scale q (d a)) (mem_univ b)]
  have he : (∏ a ∈ univ.erase b, scale q ((d + Finsupp.single b 1 : σ →₀ ℕ) a)) =
      ∏ a ∈ univ.erase b, scale q (d a) := by
    exact prod_congr rfl fun a ha => by simp [(mem_erase.mp ha).1.symm]
  rw [he, Finsupp.add_apply, Finsupp.single_eq_same, scale]
  ring

def pair (u v : Vec σ q ℝ) : ℝ := ∑ d, wt q d.val * u d * v d

theorem pair_comm (u v : Vec σ q ℝ) : pair u v = pair v u := by
  unfold pair
  exact sum_congr rfl fun d _ => by ring

@[simp] theorem pair_zero (u : Vec σ q ℝ) : pair u 0 = 0 := by simp [pair]
@[simp] theorem zero_pair (u : Vec σ q ℝ) : pair 0 u = 0 := by simp [pair]

theorem pair_add (u v w : Vec σ q ℝ) : pair u (v+w) = pair u v + pair u w := by
  simp [pair, mul_add, sum_add_distrib]

theorem add_pair (u v w : Vec σ q ℝ) : pair (u+v) w = pair u w + pair v w := by
  simp [pair, mul_add, add_mul, sum_add_distrib]

theorem pair_smul (u v : Vec σ q ℝ) (a : ℝ) : pair u (a • v) = a * pair u v := by
  unfold pair
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem smul_pair (u v : Vec σ q ℝ) (a : ℝ) : pair (a • u) v = a * pair u v := by
  rw [pair_comm, pair_smul, pair_comm]

theorem pair_sum {J : Type} [Fintype J] (u : Vec σ q ℝ) (v : J → Vec σ q ℝ) :
    pair u (∑ i, v i) = ∑ i, pair u (v i) := by
  simp only [pair, Finset.sum_apply, mul_sum]
  rw [sum_comm]

theorem sum_pair {J : Type} [Fintype J] (u : J → Vec σ q ℝ) (v : Vec σ q ℝ) :
    pair (∑ i, u i) v = ∑ i, pair (u i) v := by
  rw [pair_comm, pair_sum]
  exact sum_congr rfl fun i _ => pair_comm _ _

@[simp] theorem pair_col (u : Vec σ q ℝ) (d : Box σ q) :
    pair u (col q ℝ d.val) = wt q d.val * u d := by
  simp [pair, Subtype.val_inj]

@[simp] theorem col_pair (d : Box σ q) (v : Vec σ q ℝ) :
    pair (col q ℝ d.val) v = wt q d.val * v d := by rw [pair_comm, pair_col]

theorem pair_nonneg (u : Vec σ q ℝ) : 0 ≤ pair u u := by
  refine sum_nonneg fun d _ => ?_
  rw [mul_assoc]
  exact mul_nonneg (wt_pos d).le (mul_self_nonneg _)

theorem raise_pair_col (b : σ) (d e : Box σ q) :
    pair (raise q ℝ b (col q ℝ d.val)) (col q ℝ e.val) =
      pair (col q ℝ d.val) (lower q ℝ b (col q ℝ e.val)) := by
  rw [raise_col, pair_col, lower_col, col_pair, Pi.smul_apply, smul_eq_mul,
    col_apply, col_apply]
  by_cases h : e.val = d.val + Finsupp.single b 1
  · rw [h, wt_raise, add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same,
      ite_eq_left rfl, ite_eq_left rfl]
    ring
  · rw [ite_eq_right h]
    by_cases he : e.val b = 0
    · simp [he]
    have hne : d.val ≠ e.val - Finsupp.single b 1 := by
      intro h'
      exact h (by rw [h', restore (Nat.pos_of_ne_zero he)])
    simp [hne]

theorem raise_pair (b : σ) (u v : Vec σ q ℝ) :
    pair (raise q ℝ b u) v = pair u (lower q ℝ b v) := by
  rw [vec_eq u, vec_eq v, map_sum, sum_pair, sum_pair]
  apply sum_congr rfl
  intro d _
  rw [map_smul, smul_pair, smul_pair, map_sum, pair_sum, pair_sum]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [map_smul, pair_smul, pair_smul, raise_pair_col]

theorem inc_pair (A : σ → ι → ℤ) (i : ι) (u v : Vec σ q ℝ) :
    pair (inc q ℝ A i u) v = pair u (dec q ℝ A i v) := by
  rw [inc_apply, dec_apply, sum_pair, pair_sum]
  exact sum_congr rfl fun b _ => by rw [smul_pair, pair_smul, raise_pair]

theorem pair_inc (A : σ → ι → ℤ) (i : ι) (u v : Vec σ q ℝ) :
    pair u (inc q ℝ A i v) = pair (dec q ℝ A i u) v := by
  rw [pair_comm, inc_pair, pair_comm]

end Singmaster.Polarization.Linear
