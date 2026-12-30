module

public import Wide.Polarization.Linear.Laplacian
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extending the projection by one degree

Every skew relation in degree n evaluates to zero by the identities in
degree n - 1. Thus the prescribed values on products in degree n + 1
extend linearly and can be chosen homogeneous.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open Finset MvPolynomial
open scoped Classical

variable {ι σ : Type} {K : Type} [Field K]

private theorem factor_at_kernel {U V W : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module K U] [Module K V] [Module K W]
    (S : U →ₗ[K] V) (T : U →ₗ[K] W) (h : ∀ u, S u = 0 → T u = 0) :
    ∃ M : V →ₗ[K] W, ∀ u, M (S u) = T u := by
  have hk : LinearMap.ker S ≤ LinearMap.ker T := fun u hu => h u hu
  let m := ((LinearMap.ker S).liftQ T hk).comp S.quotKerEquivRange.symm.toLinearMap
  obtain ⟨M,hm⟩ := m.exists_extend
  refine ⟨M,fun u => ?_⟩
  let a : LinearMap.range S := ⟨S u, u, rfl⟩
  change (M.comp (LinearMap.range S).subtype) a = T u
  rw [hm]
  exact congrArg (S.ker.liftQ T hk) (S.quotKerEquivRange.symm_apply_apply (S.ker.mkQ u))

variable [Fintype σ] (A : σ → ι → ℤ) {q D : ℕ}

/-- The identities on individual homogeneous pieces of the truncated algebra. -/
structure Graded (D : ℕ) (L : Vec σ q K →ₗ[K] MvPolynomial ι K) : Prop where
  one : L (col q K 0) = 1
  homogeneous (n : ℕ) (u : Vec σ q K) : (L (cut q K n u)).IsHomogeneous n
  mul (i : ι) (n : ℕ) (hn : n < D) (u : Vec σ q K) :
    L (inc q K A i (cut q K n u)) = X i * L (cut q K n u)

theorem exists_graded_zero (K : Type) [Field K] (hq : 0 < q) :
    ∃ L : Vec σ q K →ₗ[K] MvPolynomial ι K, Graded A 0 L := by
  let d : Box σ q := ⟨0,fun _ => hq⟩
  let L : Vec σ q K →ₗ[K] MvPolynomial ι K := {
    toFun := fun u => C (u d)
    map_add' := by intros; simp
    map_smul' := by intros; simp [smul_eq_C_mul] }
  refine ⟨L,?_,?_,?_⟩
  · change C (col q K 0 d) = (1 : MvPolynomial ι K)
    simp [d]
  · intro n u
    change (C (cut q K n u d) : MvPolynomial ι K).IsHomogeneous n
    cases n with
    | zero => exact isHomogeneous_C _ _
    | succ n => simp [d, isHomogeneous_zero]
  · intro i n hn
    omega

variable [Fintype ι] {A} {L : Vec σ q K →ₗ[K] MvPolynomial ι K}

/-- Evaluate a proposed expression as a sum of multiples of the linear forms. -/
def assemble (L : Vec σ q K →ₗ[K] MvPolynomial ι K) :
    System ι σ q K →ₗ[K] MvPolynomial ι K where
  toFun u := ∑ i, X i * L (u i)
  map_add' u v := by simp [mul_add, sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum]

omit [Fintype σ] in
theorem assemble_apply (u : System ι σ q K) :
    assemble L u = ∑ i, X i * L (u i) := rfl

private theorem Graded.assemble_skew (h : Graded A D L) (v : System ι σ q K) :
    assemble L (skew q K A (piece q K D v)) = 0 := by
  cases D with
  | zero => simp [assemble_apply, skew_apply, dec_cut_zero]
  | succ n =>
    simp only [assemble_apply, skew_apply, piece_apply, map_sum, map_sub, ← cut_dec,
      h.mul _ _ (Nat.lt_succ_self n), mul_sub, sum_sub_distrib, mul_sum]
    rw [sub_eq_zero, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem Graded.factor (h : Graded A D L)
    (hinj : Function.Injective (stable q K A D)) :
    ∃ M : Vec σ q K →ₗ[K] MvPolynomial ι K, ∀ i u,
      M (inc q K A i (cut q K D u)) = X i * L (cut q K D u) := by
  have hker (u : System ι σ q K) (hu : combine q K A (piece q K D u) = 0) :
      assemble L (piece q K D u) = 0 := by
    obtain ⟨v,hv⟩ := skew_generates A D hinj u hu
    exact hv.symm ▸ h.assemble_skew v
  obtain ⟨M,hM⟩ := factor_at_kernel ((combine q K A).comp (piece q K D))
    ((assemble L).comp (piece q K D)) hker
  refine ⟨M,fun i u => ?_⟩
  simpa [combine_apply, assemble_apply, Pi.single_apply, apply_ite] using hM (Pi.single i u)

omit [Fintype σ] [Fintype ι] in
theorem cut_ne {n m : ℕ} (hne : n ≠ m) (u : Vec σ q K) :
    cut q K m (cut q K n u) = 0 := by
  funext d
  by_cases hd : d.val.degree = n
  · simp [hd,hne]
  · simp [hd]

/-- Extend by one degree, preserving the previous values and choosing a
homogeneous extension of the forced values on the next degree. -/
theorem Graded.step (h : Graded A D L)
    (hinj : Function.Injective (stable q K A D)) :
    ∃ L' : Vec σ q K →ₗ[K] MvPolynomial ι K, Graded A (D+1) L' := by
  obtain ⟨M,hM⟩ := h.factor hinj
  let L' := L + ((homogeneousComponent (D+1)).comp M - L).comp (cut q K (D+1))
  have he (u : Vec σ q K) : L' u =
      L u + (homogeneousComponent (D+1) (M (cut q K (D+1) u)) - L (cut q K (D+1) u)) :=
    rfl
  have hstay (n : ℕ) (hn : n ≠ D+1) (u : Vec σ q K) :
      L' (cut q K n u) = L (cut q K n u) := by
    simp only [he, cut_ne hn, map_zero, sub_zero, add_zero]
  have hnew (u : Vec σ q K) :
      L' (cut q K (D+1) u) = homogeneousComponent (D+1) (M (cut q K (D+1) u)) := by
    rw [he, cut_cut, add_sub_cancel]
  refine ⟨L',?_,?_,?_⟩
  · simp [he,h.one]
  · intro n u
    by_cases hn : n = D+1
    · subst n
      rw [hnew]
      exact homogeneousComponent_isHomogeneous _ _
    rw [hstay n hn]
    exact h.homogeneous n u
  · intro i n hn u
    rw [hstay n (by omega), ← cut_inc]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
    · rw [hstay _ (by omega), cut_inc, h.mul i n hlt]
    · rw [hnew, cut_inc, hM, homogeneousComponent_eq_self]
      simpa only [Nat.add_comm 1] using (isHomogeneous_X K i).mul (h.homogeneous _ u)

/-- A nonsingular Laplacian in all preceding degrees suffices to construct
a projection intertwining multiplication through degree D. -/
theorem exists_graded (hq : 0 < q)
    (hinj : ∀ n < D, Function.Injective (stable q K A n)) :
    ∃ L : Vec σ q K →ₗ[K] MvPolynomial ι K, Graded A D L := by
  induction D with
  | zero => exact exists_graded_zero A K hq
  | succ D ih =>
    obtain ⟨L,hL⟩ := ih (fun n hn => hinj n (by omega))
    exact hL.step (hinj D (Nat.lt_succ_self _))

end Singmaster.Polarization.Linear
