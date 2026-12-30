module

public import Wide.Polarization.Linear.Box

/-!
# Raising and lowering for integral linear forms

The commutator of lowering in one form and raising in another is diagonal.
Its eigenvalue on a monomial is the weighted inner product of the two columns.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open Finset MvPolynomial
open scoped Classical

variable {ι σ : Type} {q : ℕ} {K : Type} [CommRing K]
variable (q K)

def diagonal (b : σ) : Vec σ q K →ₗ[K] Vec σ q K where
  toFun u d := ((q : K) - 1 - 2 * d.val b) * u d
  map_add' u v := by ext d; simp [mul_add]
  map_smul' c u := by ext d; simp [mul_left_comm]

variable {q K}

@[simp] theorem diagonal_apply (b : σ) (u : Vec σ q K) (d : Box σ q) :
    diagonal q K b u d = ((q : K) - 1 - 2 * d.val b) * u d := rfl

@[simp] theorem diagonal_col (b : σ) (d : σ →₀ ℕ) :
    diagonal q K b (col q K d) = ((q : K) - 1 - 2 * d b) • col q K d := by
  ext e
  by_cases he : e.val = d
  · subst d; simp
  · simp [he]

private theorem add_sub_single (d : σ →₀ ℕ) {a b : σ} (h : a ≠ b) :
    d + Finsupp.single a 1 - Finsupp.single b 1 =
      d - Finsupp.single b 1 + Finsupp.single a 1 := by
  ext i
  by_cases hi : a = i
  · subst i; simp [h.symm]
  · simp [Finsupp.single_apply, hi]

variable [Fintype σ]

theorem raise_comm (a b : σ) (u : Vec σ q K) :
    raise q K a (raise q K b u) = raise q K b (raise q K a u) := by
  induction u using vec_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | unit d => simp [add_right_comm]

theorem lower_comm (a b : σ) (u : Vec σ q K) :
    lower q K a (lower q K b u) = lower q K b (lower q K a u) := by
  by_cases h : a = b
  · subst b; rfl
  induction u using vec_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | unit d =>
    simp [h, Ne.symm h, tsub_tsub, add_comm (Finsupp.single a 1),
      smul_smul, mul_comm]

theorem lower_raise_of_ne {a b : σ} (h : a ≠ b) (u : Vec σ q K) :
    lower q K a (raise q K b u) = raise q K b (lower q K a u) := by
  induction u using vec_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | unit d => simp [add_sub_single _ h.symm, h.symm]

theorem lower_raise_self (a : σ) (u : Vec σ q K) :
    lower q K a (raise q K a u) =
      raise q K a (lower q K a u) + diagonal q K a u := by
  induction u using vec_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_add_add_comm]
  | smul c x hx => simp [hx, smul_add]
  | unit d =>
    by_cases h : d.val a = 0
    · simp [h]
    have h' := restore (Nat.pos_of_ne_zero h)
    simp only [raise_col, lower_col, map_smul, Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.cast_add, Nat.cast_one, diagonal_col, h', add_tsub_cancel_right, ← add_smul]
    congr 1
    ring

variable (A : σ → ι → ℤ)

def inc (q : ℕ) (K : Type) [CommRing K] (A : σ → ι → ℤ) (i : ι) : Vec σ q K →ₗ[K] Vec σ q K :=
  ∑ b, (A b i : K) • raise q K b

theorem inc_apply (i : ι) (u : Vec σ q K) :
    inc q K A i u = ∑ b, (A b i : K) • raise q K b u := by
  simp [inc, LinearMap.sum_apply]

theorem cut_inc (i : ι) (n : ℕ) (u : Vec σ q K) :
    cut q K (n+1) (inc q K A i u) = inc q K A i (cut q K n u) := by
  simp [inc_apply, cut_raise]

theorem inc_comm (i j : ι) (u : Vec σ q K) :
    inc q K A i (inc q K A j u) = inc q K A j (inc q K A i u) := by
  rw [inc_apply A j u, map_sum, inc_apply A i u, map_sum]
  simp only [map_smul, inc_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  rw [raise_comm, smul_comm]

def dec (q : ℕ) (K : Type) [CommRing K] (A : σ → ι → ℤ) (i : ι) : Vec σ q K →ₗ[K] Vec σ q K :=
  ∑ b, (A b i : K) • lower q K b

theorem dec_apply (i : ι) (u : Vec σ q K) :
    dec q K A i u = ∑ b, (A b i : K) • lower q K b u := by
  simp [dec, LinearMap.sum_apply]

theorem cut_dec (i : ι) (n : ℕ) (u : Vec σ q K) :
    cut q K n (dec q K A i u) = dec q K A i (cut q K (n+1) u) := by
  simp [dec_apply, cut_lower]

theorem dec_comm (i j : ι) (u : Vec σ q K) :
    dec q K A i (dec q K A j u) = dec q K A j (dec q K A i u) := by
  rw [dec_apply A j u, map_sum, dec_apply A i u, map_sum]
  simp only [map_smul, dec_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  rw [lower_comm, smul_comm]

theorem cut_zero_inc (i : ι) (u : Vec σ q K) :
    cut q K 0 (inc q K A i u) = 0 := by
  simp [inc_apply, raise_cut_zero]

theorem dec_cut_zero (i : ι) (u : Vec σ q K) :
    dec q K A i (cut q K 0 u) = 0 := by
  simp [dec_apply, lower_cut_zero]

theorem cut_inc_dec (i j : ι) (n : ℕ) (u : Vec σ q K) :
    cut q K n (inc q K A i (dec q K A j u)) =
      inc q K A i (dec q K A j (cut q K n u)) := by
  cases n with
  | zero => simp [cut_zero_inc, dec_cut_zero]
  | succ n => rw [cut_inc, cut_dec]

private theorem lower_inc (a : σ) (j : ι) (u : Vec σ q K) :
    lower q K a (inc q K A j u) - inc q K A j (lower q K a u) =
      (A a j : K) • diagonal q K a u := by
  simp only [inc_apply, map_sum, map_smul, ← sum_sub_distrib]
  rw [sum_eq_single a]
  · simp [lower_raise_self, smul_add]
  · intro b _ h
    rw [lower_raise_of_ne h.symm, sub_self]
  · simp

theorem dec_inc (i j : ι) (u : Vec σ q K) :
    dec q K A i (inc q K A j u) - inc q K A j (dec q K A i u) =
      ∑ a, ((A a i : K) * A a j) • diagonal q K a u := by
  simp only [dec_apply, map_sum, map_smul, ← sum_sub_distrib, ← smul_sub,
    lower_inc, smul_smul]

/-- The commutator formula at a specified monomial. -/
theorem dec_inc_apply (i j : ι) (u : Vec σ q K) (d : Box σ q) :
    (dec q K A i (inc q K A j u) - inc q K A j (dec q K A i u)) d =
      ∑ a, ((A a i : K) * A a j) * (((q : K) - 1 - 2 * d.val a) * u d) := by
  rw [dec_inc]
  simp [Finset.sum_apply]

end Singmaster.Polarization.Linear
