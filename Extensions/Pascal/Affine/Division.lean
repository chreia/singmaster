module

public import Pascal.Affine.Target

/-!
# Division by the two grid equations

Division in one axis preserves the degree bound on the other. Two successive
uses give bounded multipliers for any element of the grid ideal.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial
open Singmaster.Products (P)

variable {K : Type*} [Field K] {m n d a b : ℕ} {i j : Fin 2}

def univAxis (K : Type*) [Field K] (m d : ℕ) : Polynomial K :=
  P m Polynomial.X ^ d

theorem univAxis_ne (K : Type*) [Field K] (m d : ℕ) : univAxis K m d ≠ 0 := by
  apply pow_ne_zero
  unfold P
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [← map_natCast Polynomial.C]
  exact Polynomial.X_sub_C_ne_zero _

theorem univAxis_degree (K : Type*) [Field K] (m d : ℕ) :
    (univAxis K m d).natDegree = d*m := by
  unfold univAxis P
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_prod]
  · simp only [← map_natCast Polynomial.C, Polynomial.natDegree_X_sub_C,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  · intro i _
    rw [← map_natCast Polynomial.C]
    exact Polynomial.X_sub_C_ne_zero _

theorem lift_axis (i : Fin 2) (m d : ℕ) :
    lift i (univAxis K m d) = axis K i m d := by
  rw [univAxis, axis, map_pow, Products.map_P, lift_X]

theorem axis_ne (h : i ≠ j) (m d : ℕ) : axis K i m d ≠ 0 := by
  intro hz
  have hh := fiber_lift h.symm 0 (univAxis K m d)
  rw [lift_axis, hz, map_zero] at hh
  exact univAxis_ne K m d hh.symm

theorem axis_degree (h : i ≠ j) (m d : ℕ) :
    (axis K i m d).degreeOf i = d*m ∧ (axis K i m d).degreeOf j = 0 := by
  have hb := lift_bounds h.symm (univAxis K m d)
  have hc := fiber_bound h.symm 0 (lift i (univAxis K m d))
  rw [fiber_lift h.symm, univAxis_degree, lift_axis] at hc
  rw [lift_axis, univAxis_degree] at hb
  exact ⟨le_antisymm hb.2 hc, hb.1⟩

theorem mod_bound (u : Polynomial K) (m d : ℕ) :
    (u % univAxis K m d).natDegree ≤ d*m := by
  rw [← univAxis_degree K]
  by_cases hh : (univAxis K m d).natDegree = 0
  · have hu := unit_of_degree_zero (univAxis_ne K m d) hh
    rw [EuclideanDomain.mod_eq_zero.mpr hu.dvd, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  exact (Polynomial.natDegree_mod_lt _ hh).le

theorem divide_axis (h : i ≠ j) (m d : ℕ) (f : Poly K) :
    ∃ r q : Poly K, f = r + axis K i m d * q ∧
      r.degreeOf i ≤ d*m ∧ r.degreeOf j ≤ f.degreeOf j := by
  let t (e : Fin 2 →₀ ℕ) := (Polynomial.X : Polynomial K) ^ e i
  let V (e : Fin 2 →₀ ℕ) := C (f.coeff e) * X j ^ (e j)
  let A := univAxis K m d
  let R (e : Fin 2 →₀ ℕ) := lift i (t e % A) * V e
  let Q (e : Fin 2 →₀ ℕ) := lift i (t e / A) * V e
  refine ⟨∑ e ∈ f.support, R e, ∑ e ∈ f.support, Q e, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    conv_lhs => rw [f.as_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hm : monomial e (f.coeff e) = C (f.coeff e) * X i ^ (e i) * X j ^ (e j) := by
      generalize f.coeff e = c
      conv_lhs => rw [← bi_recover h e]
      rw [bi, monomial_add_single,
        show Finsupp.single i (e i) = (0 : Fin 2 →₀ ℕ) + Finsupp.single i (e i) by simp,
        monomial_add_single]
      rfl
    rw [hm]
    unfold R Q
    rw [← mul_assoc (axis K i m d), ← add_mul, ← lift_axis, ← map_mul, ← map_add]
    have hh := EuclideanDomain.mod_add_div (t e) A
    change _ = lift i (t e % A + A * (t e / A)) * _
    rw [hh]
    unfold t V
    rw [map_pow,lift_X]
    ac_rfl
  · apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro e _
    have he : (V e).degreeOf i = 0 := Nat.eq_zero_of_le_zero
      ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_pow_of_ne _ h).le)
    exact (degreeOf_mul_le i _ _).trans (by
      rw [he, add_zero]
      exact (lift_bounds h.symm _).2.trans (mod_bound (t e) m d))
  · apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro e he
    unfold R
    apply (degreeOf_mul_le _ _ _).trans
    rw [(lift_bounds h.symm _).1, zero_add]
    exact (degreeOf_C_mul_le _ _ _).trans
      ((degreeOf_X_self_pow _ _).le.trans (monomial_le_degreeOf _ he))


def pureGrid (K : Type*) [Field K] (m n d : ℕ) : Ideal (Poly K) :=
  Ideal.span {axis K 0 m d, axis K 1 n d}

theorem grid_remainder (m n d : ℕ) (f : Poly K) :
    ∃ r ∈ rect K 0 1 (d*m) (d*n), f-r ∈ pureGrid K m n d := by
  obtain ⟨s,u,he,hs,_⟩ := divide_axis (i := 0) (j := 1) (by decide) m d f
  obtain ⟨r,v,hq,hr,hr'⟩ := divide_axis (i := 1) (j := 0) (by decide) n d s
  refine ⟨r, ⟨hr'.trans hs,hr⟩, Ideal.mem_span_pair.mpr ⟨u,v,?_⟩⟩
  rw [he,hq]
  ring

theorem bounded_grid_coeff {f : Poly K}
    (hmem : f ∈ pureGrid K m n d)
    (hdeg : f ∈ rect K 0 1 a b)
    (ha : d*m ≤ a) (hb : d*n ≤ b) :
    ∃ u v : Poly K, u * axis K 0 m d + v * axis K 1 n d = f ∧
      u ∈ rect K 0 1 a b ∧ v ∈ rect K 0 1 a b := by
  let A := axis K 0 m d
  let B := axis K 1 n d
  have hA : A ≠ 0 := axis_ne (j := 1) (by decide) _ _
  have hB : B ≠ 0 := axis_ne (j := 0) (by decide) _ _
  have hA' : A.degreeOf 0 = d*m ∧ A.degreeOf 1 = 0 := axis_degree (j := 1) (by decide) _ _
  have hB' : B.degreeOf 1 = d*n ∧ B.degreeOf 0 = 0 := axis_degree (j := 0) (by decide) _ _
  obtain ⟨u₀,v₀,he⟩ := Ideal.mem_span_pair.mp hmem
  obtain ⟨s,t,hs,h₀,_⟩ := divide_axis (i := 0) (j := 1) (by decide) m d v₀
  let u₁ := u₀+t*B
  have h₁ : u₁ * A = f - s * B := by
    rw [← he,hs]
    unfold u₁ A B
    ring
  have h₁' : u₁.degreeOf 0 + d*m ≤ a := by
    by_cases hz : u₁ = 0
    · simpa [hz] using ha
    rw [← hA'.1, ← degreeOf_mul_eq hz hA, h₁]
    apply (degreeOf_sub_le _ _ _).trans
    apply max_le hdeg.1
    apply (degreeOf_mul_le _ _ _).trans
    rw [hB'.2, add_zero]
    exact h₀.trans ha

  obtain ⟨u,c,hu,hu₁,hu₀⟩ := divide_axis (i := 1) (j := 0) (by decide) n d u₁
  let v := s+c*A
  have h₂ : u*A+v*B = f := by
    rw [hu] at h₁
    rw [← eq_sub_iff_add_eq.mp h₁]
    unfold v A B
    ring
  refine ⟨u,v,h₂,⟨by omega,hu₁.trans hb⟩,?_⟩
  have h₃ : v*B = f-u*A := by rw [← h₂,add_sub_cancel_left]
  have hX : (u*A).degreeOf 0 ≤ a := by
    apply (degreeOf_mul_le _ _ _).trans
    rw [hA'.1]
    omega
  have hY : (u*A).degreeOf 1 ≤ b := by
    apply (degreeOf_mul_le _ _ _).trans
    rw [hA'.2, add_zero]
    exact hu₁.trans hb
  by_cases hz : v = 0
  · simp [rect,hz]
  have hbound (i : Fin 2) (r : ℕ) (hf : f.degreeOf i ≤ r) (h : (u*A).degreeOf i ≤ r) :
      v.degreeOf i ≤ r := by
    have hh := (degreeOf_sub_le i f (u*A)).trans (max_le hf h)
    rw [← h₃,degreeOf_mul_eq hz hB] at hh
    omega
  exact ⟨hbound 0 a hdeg.1 hX, hbound 1 b hdeg.2 hY⟩

end Singmaster.Affine

