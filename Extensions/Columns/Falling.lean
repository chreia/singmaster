module

public import Columns.Fixed
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed falling factorial columns

For unnormalized falling factorials the smallest absolute critical
value strictly increases with the number of factors. The short
tangent estimate therefore applies to every pair of distinct
nontrivial lengths.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine.Column

open Polynomial Set

variable {k m i : ℕ}

/-- A maximum in the gap between consecutive zeros. -/
private theorem gap_max (hi : i+1 < k) :
    ∃ ξ ∈ Ioo (i:ℝ) (i+1:ℕ), (poly k).derivative.eval ξ = 0 ∧
      0 < |(poly k).eval ξ| ∧
      ∀ z ∈ Icc (i:ℝ) (i+1:ℕ), |(poly k).eval z| ≤ |(poly k).eval ξ| := by
  let I := Icc (i:ℝ) (i+1:ℕ)
  have hh : (i:ℝ)+1/2 ∈ I := by
    constructor <;> push_cast <;> linarith
  have hne : (poly k).eval ((i:ℝ)+1/2) ≠ 0 := by
    rw [descPochhammer_eval_eq_prod_range]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply sub_ne_zero.mpr
    rcases le_or_gt j i with h | h
    · linarith [(Nat.cast_le (α := ℝ)).mpr h]
    have h' : ((i+1:ℕ):ℝ) ≤ j := Nat.cast_le.mpr h
    push_cast at h'
    linarith
  obtain ⟨ξ,hξ,hmax⟩ := isCompact_Icc.exists_isMaxOn (show I.Nonempty from ⟨_,hh⟩)
    (f := fun x => |(poly k).eval x|) (poly k).continuous.abs.continuousOn
  have hpos := (abs_pos.mpr hne).trans_le (hmax hh)
  have hm : (poly k).eval ξ ≠ 0 := abs_pos.mp hpos
  have hzero : (poly k).eval (i:ℝ) = 0 := descPochhammer_eval_natCast_of_lt (by omega)
  have hlast : (poly k).eval ((i+1:ℕ):ℝ) = 0 := descPochhammer_eval_natCast_of_lt hi
  have hleft : i < ξ := lt_of_le_of_ne hξ.1 (by intro h; exact hm (h ▸ hzero))
  have hright : ξ < (i+1:ℕ) := lt_of_le_of_ne hξ.2 (by intro h; exact hm (h.symm ▸ hlast))
  have hn := Icc_mem_nhds hleft hright
  refine ⟨ξ,⟨hleft,hright⟩,?_,hpos,fun _ hz => hmax hz⟩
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

private theorem at_gap {z : ℝ} (hk : 0 < k) (hz : z ∈ (poly k).derivative.roots) :
    ∃ i : ℕ, i+1 < k ∧
      ∀ x ∈ Icc (i:ℝ) (i+1:ℕ), |(poly k).eval x| ≤ |(poly k).eval z| := by
  classical
  let P := (poly k).derivative
  choose f hf he hp hm using fun i : Fin (k-1) =>
    gap_max (show i.val+1 < k by omega)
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
    exact Multiset.mem_toFinset.mpr ((mem_roots (derivative_nonzero hk)).mpr (he i))
  have hd : P.natDegree = k-1 := by rw [show P = (poly k).derivative from rfl,
    natDegree_derivative,descPochhammer_natDegree]
  have hsize := (Multiset.toFinset_card_le P.roots).trans P.card_roots'
  have heq := Finset.eq_of_subset_of_card_le hsub (hsize.trans (hd.trans hcard.symm).le)
  have hmem : z ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr hz
  rw [← heq] at hmem
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨i.val,by omega,hm i⟩

private theorem smaller {z : ℝ} (hk : 2 ≤ k) (hz : z ∈ (poly (k+1)).derivative.roots) :
    ∃ y ∈ (poly k).derivative.roots, |(poly k).eval y| < |(poly (k+1)).eval z| := by
  obtain ⟨i,hi,hmax⟩ := at_gap (by omega) hz
  have hk' : 0 < k := by omega
  cases i with
  | zero =>
    obtain ⟨y,hy,he,hp,_⟩ := gap_max (show 0+1 < k by omega)
    refine ⟨y,(mem_roots (derivative_nonzero hk')).mpr he,?_⟩
    apply lt_of_lt_of_le _ (hmax y ⟨hy.1.le,hy.2.le⟩)
    rw [descPochhammer_succ_eval,abs_mul]
    have hlo : (1:ℝ) < |y-k| := by
      have h1 : y < 1 := by simpa using hy.2
      have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
      linarith [neg_le_abs (y-k)]
    exact lt_mul_of_one_lt_right hp hlo
  | succ i =>
    obtain ⟨y,hy,he,hp,_⟩ := gap_max (show i+1 < k by omega)
    refine ⟨y,(mem_roots (derivative_nonzero hk')).mpr he,?_⟩
    have hy' : y+1 ∈ Icc ((i+1:ℕ):ℝ) (i+1+1:ℕ) := by
      obtain ⟨hl,hr⟩ := hy
      constructor <;> push_cast at * <;> linarith
    apply lt_of_lt_of_le _ (hmax (y+1) hy')
    unfold poly
    rw [descPochhammer_succ_left,eval_mul,eval_X,eval_comp,eval_sub,eval_X,
      eval_one,add_sub_cancel_right,abs_mul]
    exact lt_mul_of_one_lt_left hp (by linarith [le_abs_self (y+1),hy.1,Nat.cast_nonneg (α := ℝ) i])


private theorem descend {z : ℝ} (hk : 2 ≤ k) (hkm : k < m)
    (hz : z ∈ (poly m).derivative.roots) :
    ∃ y ∈ (poly k).derivative.roots, |(poly k).eval y| < |(poly m).eval z| := by
  change k+1 ≤ m at hkm
  induction m,hkm using Nat.le_induction generalizing z with
  | base => exact smaller hk hz
  | succ m _ ih =>
    obtain ⟨w,hw,hlt⟩ := smaller (show 2 ≤ m by omega) hz
    obtain ⟨y,hy,hl⟩ := ih hw
    exact ⟨y,hy,hl.trans hlt⟩

theorem unscaled_exclusive (hk : 2 ≤ k) (hkm : k < m) :
    ∃ ξ : ℝ, (poly k).derivative.eval ξ = 0 ∧
      ∀ z ∈ (poly m).derivative.roots, |(poly k).eval ξ| < |(poly m).eval z| := by
  classical
  let S := (poly k).derivative.roots.toFinset
  have hp : 0 < k := by omega
  obtain ⟨y,_,he,_⟩ := gap_max (show 0+1 < k by omega)
  have hs : S.Nonempty :=
    ⟨y,Multiset.mem_toFinset.mpr ((mem_roots (derivative_nonzero hp)).mpr he)⟩
  obtain ⟨ξ,hξ,hmin⟩ := Finset.exists_min_image S (fun x => |(poly k).eval x|) hs
  refine ⟨ξ,(mem_roots (derivative_nonzero hp)).mp (Multiset.mem_toFinset.mp hξ),
    fun z hz => ?_⟩
  obtain ⟨w,hw,hlt⟩ := descend hk hkm hz
  exact (hmin w (Multiset.mem_toFinset.mpr hw)).trans_lt hlt

theorem unscaled_point (hk : 2 ≤ k) (hkm : k < m) :
    ∃ ξ : ℝ, (realPoly (descPochhammer ℤ k)).derivative.eval ξ = 0 ∧
      (realPoly (critical (descPochhammer ℤ m))).eval
        ((realPoly (descPochhammer ℤ k)).eval ξ) ≠ 0 := by
  obtain ⟨ξ,hξ,he⟩ := unscaled_exclusive hk hkm
  have hm : 0 < m := by omega
  have hr (j : ℕ) : realPoly (descPochhammer ℤ j) = poly j := by simp [realPoly,poly]
  refine ⟨ξ,?_,critical_ne _ ?_ ?_ ?_⟩
  · rw [hr,hξ]
  · rw [hr]
    exact derivative_nonzero hm
  · rw [hr]
    exact (derivative_roots hm).1
  · rw [hr,hr]
    intro z hz eq
    exact (he z hz).ne (congrArg abs eq.symm)


theorem finite_falling_values (h : IntegralTangents) (hk : 2 ≤ k) (hkm : k < m) :
    {t : ℕ | ∃ n N : ℕ, k ≤ n ∧ m ≤ N ∧ n.descFactorial k = t ∧ N.descFactorial m = t}.Finite := by
  obtain ⟨ξ,hξ,hc⟩ := unscaled_point hk hkm
  have hf : (descPochhammer ℤ k).natDegree ≠ 0 := by rw [descPochhammer_natDegree]; omega
  have hg : (descPochhammer ℤ m).natDegree ≠ 0 := by rw [descPochhammer_natDegree]; omega
  obtain ⟨H,hH⟩ := second_bounded h hf hg hξ hc hkm (m^m)
  refine (Finset.finite_toSet (Finset.range (H^m+1))).subset ?_
  rintro t ⟨n,N,hn,hN,e,e'⟩
  have hp : N^m ≤ m^m*n^k := by
    calc
      _ ≤ (m * (N+1-m))^m := Nat.pow_le_pow_left (by
        have hm : 0 < m := by omega
        have ht := Nat.mul_le_mul_right (N-m) hm
        rw [Nat.one_mul] at ht
        rw [show N+1-m = N-m+1 by omega,Nat.mul_add,Nat.mul_one]
        omega) _
      _ = m^m*(N+1-m)^m := Nat.mul_pow ..
      _ ≤ m^m*N.descFactorial m := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ ≤ m^m*n^k := by rw [e',← e]; exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hd : (descPochhammer ℤ k).derivative.eval (n:ℤ) ≠ 0 := by
    intro hz
    have hz' : (realPoly (descPochhammer ℤ k)).derivative.eval (n:ℝ) = 0 := by
      rw [derivative_map,eval_map,eval₂_at_natCast,hz,map_zero]
    have hr : realPoly (descPochhammer ℤ k) = poly k := by simp [realPoly,poly]
    rw [hr] at hz'
    exact no_root_after (by omega : 0 < k) (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hn)) hz'
  have h' := hH n N (by omega) hp hd (by
    rw [descPochhammer_eval_eq_descFactorial,descPochhammer_eval_eq_descFactorial,e,e'])
  apply Finset.mem_range.mpr
  rw [← e']
  exact Nat.lt_succ_of_le ((Nat.descFactorial_le_pow N m).trans (Nat.pow_le_pow_left h' m))

end Singmaster.Affine.Column

