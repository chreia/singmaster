module

public import Pascal.Affine.Division

/-!
# From grid separation to one bounded polynomial identity

The target certificate is obtained over the given field. All multipliers
are bounded in each coordinate, including the two grid coefficients.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial

variable {K : Type*} [Field K] {ι τ : Type*} {m n a b d : ℕ}
  {T : Finset τ} {φ : τ → K × K} {F : ι → Poly K}

theorem reduce_multipliers [Fintype ι] {A : Poly K} (ha : A ∈ gridIdeal m n d F) :
    ∃ H : ι → Poly K, (∀ i, H i ∈ rect K 0 1 (d*m) (d*n)) ∧
      A + ∑ i, H i * F i ∈ pureGrid K m n d := by
  obtain ⟨u,r,hr,he⟩ := Ideal.mem_span_insert.mp ha
  obtain ⟨v,s,hs,hr'⟩ := Ideal.mem_span_insert.mp hr
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs
  choose H hH hm using fun i => grid_remainder m n d (-c i)
  refine ⟨H, hH, ?_⟩
  have h₁ : u * axis K 0 m d + v * axis K 1 n d ∈ pureGrid K m n d :=
    Ideal.mem_span_pair.mpr ⟨u,v,rfl⟩
  have h₂ : ∑ i, (-c i - H i) * F i ∈ pureGrid K m n d := by
    apply Ideal.sum_mem
    intro i _
    exact (pureGrid K m n d).mul_mem_right _ (hm i)
  have hh := (pureGrid K m n d).sub_mem h₁ h₂
  simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hc] at hh
  rw [he,hr']
  convert hh using 1
  ring

theorem transfer [Fintype K] [Fintype ι]
    (h₀ : ∃ i, F i ≠ 0) (hsep : separated m n T φ F)
    (hdeg : ∀ i, (F i).degreeOf 0 ≤ a ∧ (F i).degreeOf 1 ≤ b)
    (hcard : 2*a*b+2*a+2*b < Fintype.card K)
    (hT : T.card < Fintype.card K)
    (hgood : good T φ (axis K 0 m d)) :
    ∃ A H₀ H₁ : Poly K, ∃ H : ι → Poly K,
      A = H₀ * axis K 0 m d + H₁ * axis K 1 n d - ∑ i, H i * F i ∧
      A.degreeOf 0 ≤ 3*a ∧ A.degreeOf 1 ≤ 3*b ∧ good T φ A ∧
      (∀ i, H i ∈ rect K 0 1 (d*m+4*a) (d*n+4*b)) ∧
      H₀ ∈ rect K 0 1 (d*m+4*a) (d*n+4*b) ∧
      H₁ ∈ rect K 0 1 (d*m+4*a) (d*n+4*b) := by
  obtain ⟨A,⟨ha,hb⟩,hi,hg⟩ := target_candidate h₀ hsep hdeg hcard hT hgood
  obtain ⟨H,hH,hm⟩ := reduce_multipliers hi
  have hbound : A + ∑ i, H i * F i ∈ rect K 0 1 (d*m+4*a) (d*n+4*b) := by
    constructor
    · apply (degreeOf_add_le _ _ _).trans
      apply max_le (by omega)
      apply (degreeOf_sum_le _ _ _).trans
      apply Finset.sup_le
      intro i _
      exact (degreeOf_mul_le _ _ _).trans
        ((Nat.add_le_add (hH i).1 (hdeg i).1).trans (by omega))
    · apply (degreeOf_add_le _ _ _).trans
      apply max_le (by omega)
      apply (degreeOf_sum_le _ _ _).trans
      apply Finset.sup_le
      intro i _
      exact (degreeOf_mul_le _ _ _).trans
        ((Nat.add_le_add (hH i).2 (hdeg i).2).trans (by omega))
  obtain ⟨H₀,H₁,he,hh₀,hh₁⟩ :=
    bounded_grid_coeff hm hbound (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  refine ⟨A,H₀,H₁,H,eq_sub_iff_add_eq.mpr he.symm,ha,hb,hg,?_,hh₀,hh₁⟩
  intro i
  exact ⟨(hH i).1.trans (Nat.le_add_right _ _), (hH i).2.trans (Nat.le_add_right _ _)⟩

end Singmaster.Affine

