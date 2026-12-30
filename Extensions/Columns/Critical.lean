module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A critical value of one column absent from the other

All derivative roots lie in the interval between the extreme zeros.
On passing to the next column the maximum absolute value on that
interval strictly decreases after normalization by the factorial.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine.Column

open Polynomial Set

abbrev poly (k : ℕ) := descPochhammer ℝ k

variable {k m : ℕ}

theorem derivative_nonzero (hk : 0 < k) : (poly k).derivative ≠ 0 := by
  rw [Polynomial.derivative_ne_zero, descPochhammer_natDegree]
  exact hk.ne'

/-- The derivative splits over the reals, and every critical point
is strictly between zero and k−1. -/
theorem derivative_roots (hk : 0 < k) :
    (poly k).derivative.Splits ∧
    ∀ z ∈ (poly k).derivative.roots, z ∈ Ioo (0:ℝ) (k-1:ℕ) := by
  classical
  let P := (poly k).derivative
  have hx (i : Fin (k-1)) : ∃ z : ℝ, z ∈ Ioo (i.val : ℝ) (i.val+1:ℕ) ∧ P.eval z = 0 := by
    have hl : (i.val : ℝ) < (i.val+1:ℕ) := by exact_mod_cast Nat.lt_succ_self _
    obtain ⟨z,hz,h⟩ := exists_deriv_eq_zero (f := fun x => (poly k).eval x) hl
      (poly k).continuousOn (by
        rw [descPochhammer_eval_natCast_of_lt (by omega : i.val < k),
          descPochhammer_eval_natCast_of_lt (by omega : i.val+1 < k)])
    exact ⟨z,hz,(poly k).deriv.symm.trans h⟩
  choose f hf hf' using hx
  have hfmono : StrictMono f := by
    intro i j hij
    exact (hf i).2.trans_le ((Nat.cast_le.mpr (show i.val + 1 ≤ j.val from hij)).trans
      (hf j).1.le)
  let S := Finset.univ.image f
  have hcard : S.card = k-1 := by
    rw [show S = Finset.univ.image f from rfl,Finset.card_image_of_injective _ hfmono.injective,
      Finset.card_univ,Fintype.card_fin]
  have hsub : S ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots (derivative_nonzero hk)).mpr (hf' i))
  have hd : P.natDegree = k-1 := by rw [show P = (poly k).derivative from rfl,
    natDegree_derivative,descPochhammer_natDegree]
  have hsize := (Multiset.toFinset_card_le P.roots).trans P.card_roots'
  have heq := Finset.eq_of_subset_of_card_le hsub (hsize.trans (hd.trans hcard.symm).le)
  constructor
  · apply splits_iff_card_roots.mpr
    exact le_antisymm P.card_roots'
      ((hd.trans hcard.symm).le.trans ((Finset.card_le_card hsub).trans
        (Multiset.toFinset_card_le P.roots)))
  intro z hz
  have hmem : z ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr hz
  rw [← heq] at hmem
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨(Nat.cast_nonneg _).trans_lt (hf i).1,
    (hf i).2.trans_le (Nat.cast_le.mpr i.isLt)⟩

theorem no_root_after (hk : 0 < k) {x : ℝ} (hx : (k-1:ℕ) ≤ x) :
    (poly k).derivative.eval x ≠ 0 := by
  intro hz
  exact (not_lt.mpr hx) ((derivative_roots hk).2 x
    ((mem_roots (derivative_nonzero hk)).mpr hz)).2

private theorem nonzero_half (k : ℕ) : (poly k).eval (1/2) ≠ 0 := by
  rw [descPochhammer_eval_eq_prod_range]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have : (1:ℝ)/2 ≠ i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst i
      norm_num
    have hi : (1:ℝ) ≤ i := by exact_mod_cast h
    linarith
  exact sub_ne_zero.mpr this


private theorem maximum (hk : 2 ≤ k) :
    ∃ ξ : ℝ, (poly k).derivative.eval ξ = 0 ∧
      0 < |(poly k).eval ξ| ∧
      ∀ z ∈ Icc (0:ℝ) (k-1:ℕ), |(poly k).eval z| ≤ |(poly k).eval ξ| := by
  let I := Icc (0:ℝ) (k-1:ℕ)
  have hp : (1:ℝ) ≤ (k-1:ℕ) := by exact_mod_cast (show 1 ≤ k-1 by omega)
  have hh : (1:ℝ)/2 ∈ I := ⟨by norm_num, (by norm_num : (1:ℝ)/2 ≤ 1).trans hp⟩
  obtain ⟨ξ,hξ,hmax⟩ := isCompact_Icc.exists_isMaxOn (show I.Nonempty from ⟨1/2,hh⟩)
    (f := fun x => |(poly k).eval x|) (poly k).continuous.abs.continuousOn
  have hpos := (abs_pos.mpr (nonzero_half k)).trans_le (hmax hh)
  have hm : (poly k).eval ξ ≠ 0 := abs_pos.mp hpos
  have hzero : (poly k).eval 0 = 0 := descPochhammer_ne_zero_eval_zero ℝ (by omega)
  have hlast : (poly k).eval ((k-1:ℕ):ℝ) = 0 := descPochhammer_eval_natCast_of_lt (by omega)
  have hleft : 0 < ξ := lt_of_le_of_ne hξ.1 (by intro h; exact hm (h ▸ hzero))
  have hright : ξ < (k-1:ℕ) := lt_of_le_of_ne hξ.2 (by intro h; exact hm (h.symm ▸ hlast))
  have hn := Icc_mem_nhds hleft hright
  refine ⟨ξ,?_,hpos,fun _ hz => hmax hz⟩
  rw [← (poly k).deriv]
  rcases lt_or_gt_of_ne hm with h | h
  · have hmin : IsMinOn (fun x => (poly k).eval x) I ξ := by
      intro z hz
      have ha : |(poly k).eval z| ≤ |(poly k).eval ξ| := hmax hz
      rw [abs_of_neg h] at ha
      exact le_of_neg_le_neg (le_trans (neg_le_abs _) ha)
    exact (hmin.isLocalMin hn).deriv_eq_zero
  · have hm' : IsMaxOn (fun x => (poly k).eval x) I ξ := by
      intro z hz
      have ha : |(poly k).eval z| ≤ |(poly k).eval ξ| := hmax hz
      rw [abs_of_pos h] at ha
      exact (le_abs_self _).trans ha
    exact (hm'.isLocalMax hn).deriv_eq_zero


private theorem drop (hk : 2 ≤ k) {y : ℝ} (hy : y ∈ Icc (0:ℝ) k) :
    ∃ z ∈ Icc (0:ℝ) (k-1:ℕ), |(poly (k+1)).eval y| ≤ k * |(poly k).eval z| := by
  have hp : (1:ℝ) ≤ (k-1:ℕ) := by exact_mod_cast (show 1 ≤ k-1 by omega)
  by_cases h : y ≤ 1
  · refine ⟨y,⟨hy.1,h.trans hp⟩,?_⟩
    rw [descPochhammer_succ_eval, abs_mul, mul_comm, abs_of_nonpos (sub_nonpos.mpr hy.2)]
    exact mul_le_mul_of_nonneg_right (by linarith [hy.1]) (abs_nonneg _)
  refine ⟨y-1,⟨by linarith,?_⟩,?_⟩
  · rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    linarith [hy.2]
  unfold poly
  rw [descPochhammer_succ_left,eval_mul,eval_X,eval_comp,eval_sub,eval_X,eval_one,
    abs_mul,abs_of_nonneg hy.1]
  exact mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)

private theorem next_bound (hm : 2 ≤ m) {u : ℝ} (hu : 0 < u)
    (ih : ∀ z ∈ Icc (0:ℝ) (m-1:ℕ), k.factorial * |(poly m).eval z| ≤ m.factorial * u)
    (y : ℝ) (hy : y ∈ Icc (0:ℝ) m) :
    k.factorial * |(poly (m+1)).eval y| < (m+1).factorial * u := by
  obtain ⟨z,hz,he⟩ := drop hm (y := y) hy
  calc
    _ ≤ k.factorial * (m * |(poly m).eval z|) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (m:ℝ) * (k.factorial * |(poly m).eval z|) := mul_left_comm _ _ _
    _ ≤ (m:ℝ) * (m.factorial * u) := mul_le_mul_of_nonneg_left (ih z hz) (by positivity)
    _ < _ := by
      rw [Nat.factorial_succ,Nat.cast_mul,mul_assoc]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (by positivity)


private theorem maximum_bound (hk : 2 ≤ k) (hkm : k ≤ m)
    {u : ℝ} (hu : 0 < u)
    (h : ∀ z ∈ Icc (0:ℝ) (k-1:ℕ), |(poly k).eval z| ≤ u)
    (y : ℝ) (hy : y ∈ Icc (0:ℝ) (m-1:ℕ)) :
    k.factorial * |(poly m).eval y| ≤ m.factorial * u := by
  induction m, hkm using Nat.le_induction generalizing y with
  | base => exact mul_le_mul_of_nonneg_left (h y hy) (by positivity)
  | succ m hkm ih =>
    exact (next_bound (hk.trans hkm) hu ih y hy).le


/-- A critical point of the first column whose value, after the same
scaling by both factorials, is larger in absolute value than every
critical value of the second column. -/
theorem exclusive (hk : 2 ≤ k) (hkm : k < m) :
    ∃ ξ : ℝ, (poly k).derivative.eval ξ = 0 ∧
      ∀ z ∈ (poly m).derivative.roots,
        k.factorial * |(poly m).eval z| < m.factorial * |(poly k).eval ξ| := by
  obtain ⟨ξ,hξ,hp,hh⟩ := maximum hk
  refine ⟨ξ,hξ,?_⟩
  intro z hz
  have h := (derivative_roots (show 0 < m by omega)).2 z hz
  obtain _ | m := m
  · omega
  exact next_bound (show 2 ≤ m by omega) hp
    (maximum_bound hk (show k ≤ m by omega) hp hh) z ⟨h.1.le,h.2.le⟩

end Singmaster.Affine.Column

