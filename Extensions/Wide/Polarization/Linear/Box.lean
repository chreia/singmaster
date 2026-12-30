module

public import Wide.Polarization.Linear.API
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A monomial box with bounded exponents

A vector records the coefficients of all monomials with every exponent below q.
The raising operator drops the terms that cross this boundary. The factor
i(q-i) in the lowering operator ensures the same rule is compatible with lowering.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open Finset MvPolynomial
open scoped Classical

variable {σ : Type} {q : ℕ}

/-- Allowed exponents in the algebra truncated by the individual q-th powers. -/
abbrev Box (σ : Type) (q : ℕ) := {d : σ →₀ ℕ // ∀ b, d b < q}

instance boxFintype [Fintype σ] : Fintype (Box σ q) :=
  Fintype.ofInjective (fun d : Box σ q => (fun b => (⟨d.val b, d.property b⟩ : Fin q)))
    (fun _ _ h => Subtype.ext (Finsupp.ext (fun b => congrArg Fin.val (congrFun h b))))

abbrev Vec (σ : Type) (q : ℕ) (K : Type) := Box σ q → K

variable (q) (K : Type) [CommRing K]

/-- The column of a monomial, zero if it falls outside the box. -/
def col (d : σ →₀ ℕ) : Vec σ q K :=
  fun e => if e.val = d then 1 else 0

variable {q K}

@[simp] theorem col_apply (d : σ →₀ ℕ) (e : Box σ q) :
    col q K d e = if e.val = d then 1 else 0 := rfl

theorem col_out {d : σ →₀ ℕ} (hd : ¬∀ b, d b < q) : col q K d = 0 := by
  funext e
  simp [show e.val ≠ d from fun h => hd (h ▸ e.property)]

theorem col_basis (e : Box σ q) : col q K e.val = Pi.single e 1 := by
  ext d
  simp [Pi.single_apply, Subtype.val_inj]

variable [Fintype σ]

theorem vec_eq (u : Vec σ q K) : u = ∑ d, u d • col q K d.val := by
  ext e
  simp [Finset.sum_apply, Subtype.val_inj]

variable (q K)

def extend {V : Type} [AddCommMonoid V] [Module K V]
    (f : Box σ q → V) : Vec σ q K →ₗ[K] V where
  toFun u := ∑ d, u d • f d
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum, mul_smul]

variable {q K}

@[simp] theorem extend_col {V : Type} [AddCommMonoid V] [Module K V] (f : Box σ q → V)
    (d : Box σ q) : extend q K f (col q K d.val) = f d := by
  simp [extend, Subtype.val_inj, ite_smul]

theorem vec_induction {P : Vec σ q K → Prop} (u : Vec σ q K)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : K) (x), P x → P (a • x))
    (unit : ∀ d : Box σ q, P (col q K d.val)) : P u := by
  rw [vec_eq u]
  exact Finset.sum_induction _ _ add zero (fun d _ => smul _ _ (unit d))

variable (q K)

/-- Multiplication by a variable, dropping terms outside the allowed box. -/
def raise (b : σ) : Vec σ q K →ₗ[K] Vec σ q K :=
  extend q K fun d => col q K (d.val + Finsupp.single b 1)

/-- The lowering operator with coefficient i(q-i) on exponent i. -/
def lower (b : σ) : Vec σ q K →ₗ[K] Vec σ q K :=
  extend q K fun d =>
    ((d.val b : K) * ((q : K) - d.val b)) • col q K (d.val - Finsupp.single b 1)

/-- Projection to homogeneous degree n. -/
def cut (n : ℕ) : Vec σ q K →ₗ[K] Vec σ q K where
  toFun u d := if d.val.degree = n then u d else 0
  map_add' u v := by ext d; simp only [Pi.add_apply]; split <;> simp
  map_smul' c u := by ext d; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

variable {q K}

omit [Fintype σ] in
@[simp] theorem cut_apply (n : ℕ) (u : Vec σ q K) (d : Box σ q) :
    cut q K n u d = if d.val.degree = n then u d else 0 := rfl

omit [Fintype σ] in
@[simp] theorem cut_col (n : ℕ) (d : σ →₀ ℕ) :
    cut q K n (col q K d) = if d.degree = n then col q K d else 0 := by
  ext e
  by_cases he : e.val = d
  · subst d
    split <;> simp_all
  · split <;> simp [he]

omit [Fintype σ] in
@[simp] theorem cut_cut (n : ℕ) (u : Vec σ q K) :
    cut q K n (cut q K n u) = cut q K n u := by ext d; simp only [cut_apply]; split <;> simp_all

@[simp] theorem raise_col (b : σ) (d : σ →₀ ℕ) :
    raise q K b (col q K d) = col q K (d + Finsupp.single b 1) := by
  by_cases hd : ∀ i, d i < q
  · exact extend_col _ (⟨d,hd⟩ : Box σ q)
  rw [col_out hd, map_zero, col_out]
  exact fun h => hd fun i => lt_of_le_of_lt (by simp) (h i)

@[simp] theorem lower_col (b : σ) (d : σ →₀ ℕ) :
    lower q K b (col q K d) =
    ((d b : K) * ((q : K) - d b)) • col q K (d - Finsupp.single b 1) := by
  by_cases hd : ∀ i, d i < q
  · exact extend_col _ (⟨d,hd⟩ : Box σ q)
  rw [col_out hd, map_zero]
  by_cases h : ∀ i, (d - Finsupp.single b 1 : σ →₀ ℕ) i < q
  · push Not at hd
    obtain ⟨i,hi⟩ := hd
    specialize h i
    simp only [Finsupp.tsub_apply, Finsupp.single_apply] at h
    split at h
    · subst i
      simp [show d b = q by omega]
    · omega
  · simp [col_out h]

omit [Fintype σ] in
theorem restore {d : σ →₀ ℕ} {b : σ} (h : 0 < d b) :
    d - Finsupp.single b 1 + Finsupp.single b 1 = d := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split
  · subst i; omega
  · omega

omit [Fintype σ] in
theorem sub_single_degree {d : σ →₀ ℕ} {b : σ} (h : 0 < d b) :
    Finsupp.degree (d - Finsupp.single b 1) + 1 = d.degree := by
  simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree (restore h)

theorem cut_raise (b : σ) (n : ℕ) (u : Vec σ q K) :
    cut q K (n+1) (raise q K b u) = raise q K b (cut q K n u) := by
  induction u using vec_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | unit d => simp [apply_ite (raise q K b)]

theorem cut_lower (b : σ) (n : ℕ) (u : Vec σ q K) :
    cut q K n (lower q K b u) = lower q K b (cut q K (n+1) u) := by
  induction u using vec_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | unit d =>
    by_cases h : d.val b = 0
    · simp [apply_ite (lower q K b), h]
    have he : d.val.degree = n+1 ↔ Finsupp.degree (d.val - Finsupp.single b 1) = n := by
      have := sub_single_degree (Nat.pos_of_ne_zero h)
      omega
    simp [apply_ite (lower q K b), he, smul_ite]

theorem raise_cut_zero (b : σ) (u : Vec σ q K) :
    cut q K 0 (raise q K b u) = 0 := by
  induction u using vec_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | unit d => simp

theorem lower_cut_zero (b : σ) (u : Vec σ q K) :
    lower q K b (cut q K 0 u) = 0 := by
  induction u using vec_induction with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]
  | unit d =>
    by_cases h : d.val b = 0
    · simp [apply_ite (lower q K b), h]
    have := sub_single_degree (Nat.pos_of_ne_zero h)
    simp [show d.val.degree ≠ 0 by omega]

end Singmaster.Polarization.Linear
