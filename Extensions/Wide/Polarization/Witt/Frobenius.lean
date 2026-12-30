module

public import Wide.Polarization.Witt.Euler

/-!
# Frobenius descent on the kernel of the two operators
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι K : Type} {p : ℕ} [Fact p.Prime]

theorem coeff_pth [CommRing K] [CharP K p] (F : MvPolynomial ι K) (d : ι →₀ ℕ) :
    (F^p).coeff (p • d) = (F.coeff d)^p := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG =>
    simp [add_pow_char, hF, hG]
  | monomial e c =>
    have hp := (Fact.out : p.Prime).pos
    have hs : p • e = p • d ↔ e = d := by
      constructor
      · intro h
        ext j
        apply Nat.eq_of_mul_eq_mul_left hp
        simpa only [Finsupp.smul_apply, smul_eq_mul] using DFunLike.congr_fun h j
      · rintro rfl; rfl
    rw [monomial_pow, coeff_monomial, coeff_monomial]
    by_cases h : e = d <;> simp [hs, h, hp.ne']

theorem weight_ne_zero (j : ι × Bool) : weight p j ≠ 0 := by
  unfold weight
  split
  · exact (Fact.out : p.Prime).ne_zero
  · exact one_ne_zero

theorem exponent_zero {d : ι × Bool →₀ ℕ} (h : Finsupp.weight (weight p) d = 0) :
    d = 0 := by
  ext j
  exact Nat.eq_zero_of_le_zero ((Finsupp.le_weight _ (weight_ne_zero j) d).trans h.le)

theorem field_pth (a : ZMod p) : a^p = a := by
  have h := map_natCast (frobenius (ZMod p) p) a.val
  rw [ZMod.natCast_zmod_val] at h
  exact h

theorem base_pth {F : Scalar ι (ZMod p)} (h : ∀ i, gen p (i,false) F = 0) :
    ∃ G : Scalar ι (ZMod p), G^p = F := by
  have hz : ∀ j, pderiv j F = 0 := by
    rintro ⟨i,b⟩
    cases b
    · exact (both_zero (h i)).1
    · exact (both_zero (h i)).2
  have hd (d : ι × Bool →₀ ℕ) (hd : d ∈ F.support) (j : ι × Bool) : p ∣ d j := by
    have he := coeff_euler j F d
    rw [hz, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at he
    exact (CharP.cast_eq_zero_iff (ZMod p) p _).mp
      ((mul_eq_zero.mp he.symm).resolve_left (mem_support_iff.mp hd))
  let cut (d : ι × Bool →₀ ℕ) := d.mapRange (· / p) (Nat.zero_div p)
  refine ⟨∑ d ∈ F.support, monomial (cut d) (F.coeff d), ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  apply Finset.sum_congr rfl
  intro d hd'
  have hdd : p • cut d = d := by
    ext j
    simp only [Finsupp.smul_apply, smul_eq_mul, cut, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (hd d hd' j)
  rw [monomial_pow, hdd, field_pth]

theorem gen_top_pth [CommRing K] [CharP K p] (F : Scalar ι K) (i : ι) :
    gen p (i,true) (F^p) = (gen p (i,false) F)^p := by
  change (series (coordinate p) (F^p)).coeff (Finsupp.single (i,false) p) =
    ((series (coordinate p) F).coeff (Finsupp.single (i,false) 1))^p
  rw [map_pow, ← Finsupp.smul_single_one, coeff_pth]

/-- Below p² the only simultaneous kernel of the two generators consists of
constants. The first generator forces a p-th power, and the second forces
the root to be a p-th power again. -/
theorem kernel_constant {F : Scalar ι (ZMod p)}
    (hF : F.weightedTotalDegree (weight p) < p*p) (h : ∀ j, gen p j F = 0) :
    ∃ a : ZMod p, F = C a := by
  obtain ⟨G,rfl⟩ := base_pth (fun i => h (i,false))
  have hG (i : ι) : gen p (i,false) G = 0 := by
    have he := h (i,true)
    rw [gen_top_pth] at he
    by_contra hn
    exact pow_ne_zero _ hn he
  obtain ⟨H,rfl⟩ := base_pth hG
  have hc : H = C (H.coeff 0) := by
    apply eq_monomial_of_support_subset_singleton
    intro d hd
    have hm : p • p • d ∈ ((H^p)^p).support := by
      rw [mem_support_iff, coeff_pth, coeff_pth]
      exact pow_ne_zero _ (pow_ne_zero _ (mem_support_iff.mp hd))
    have ht := (le_weightedTotalDegree _ hm).trans_lt hF
    rw [map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at ht
    apply exponent_zero (p := p)
    exact Nat.eq_zero_of_not_pos (fun hz => (not_le.mpr ht) (Nat.le_mul_of_pos_right _ hz))
  exact ⟨((H.coeff 0)^p)^p, by rw [map_pow, map_pow]; exact congrArg (fun F => (F^p)^p) hc⟩

theorem gen_lower {F : Scalar ι (ZMod p)} {j : ι × Bool} (hn : gen p j F ≠ 0) :
    (gen p j F).weightedTotalDegree (weight p) < F.weightedTotalDegree (weight p) := by
  have hu (e) (he : e ∈ (gen p j F).support) :
      Finsupp.weight (weight p) e < F.weightedTotalDegree (weight p) := by
    obtain ⟨f,hf,hh⟩ := gen_weight (balanced_weight p) j he
    have hp : 0 < weight p j := Nat.pos_of_ne_zero (weight_ne_zero _)
    exact (Nat.lt_add_of_pos_left hp).trans_le (hh.le.trans (le_weightedTotalDegree _ hf))
  obtain ⟨e,he⟩ := exists_coeff_ne_zero hn
  have hp := hu e (mem_support_iff.mpr he)
  have h : (gen p j F).weightedTotalDegree (weight p) ≤
      F.weightedTotalDegree (weight p) - 1 :=
    Finset.sup_le_iff.mpr (fun d hd => Nat.le_sub_one_of_lt (hu d hd))
  omega

/-- The distribution pairing separates polynomials throughout the range. -/
theorem detect {F : Scalar ι (ZMod p)}
    (hF : F.weightedTotalDegree (weight p) < p*p)
    (h : ∀ D : Scalar ι (ZMod p), score p D F = 0) : F = 0 := by
  generalize hd : F.weightedTotalDegree (weight p) = n
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    have hg (j : ι × Bool) : gen p j F = 0 := by
      by_contra hn
      have hl := gen_lower hn
      apply hn
      refine ih _ (hl.trans_eq hd) (hl.trans hF) ?_ rfl
      intro D
      rw [← op_X, ← score_mul]
      exact h _
    obtain ⟨a, ha⟩ := kernel_constant hF hg
    have hh := h 1
    rw [score_one, ha, constantCoeff_C] at hh
    rw [ha, hh, map_zero]

end Singmaster.Polarization.Witt

