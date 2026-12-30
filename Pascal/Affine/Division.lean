module

public import Pascal.Affine.Split

/-!
# Division on each grid axis

The same one-variable division used for the eliminant controls the
coefficients of the two grid polynomials.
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

theorem axis_ne (_h : i ≠ j) (m d : ℕ) : axis K i m d ≠ 0 := by

  intro hz
  rw [← lift_axis] at hz
  exact univAxis_ne K m d (lift_injective i (hz.trans (map_zero _).symm))

theorem axis_degree (h : i ≠ j) (m d : ℕ) :
    (axis K i m d).degreeOf i = d*m ∧ (axis K i m d).degreeOf j = 0 := by
  have hb := lift_bounds h.symm (univAxis K m d)
  obtain ⟨H, he, hh⟩ := project h _ hb.1
  obtain rfl := lift_injective i he
  rw [univAxis_degree, lift_axis] at hb hh
  exact ⟨le_antisymm hb.2 hh, hb.1⟩

theorem divide_axis (h : i ≠ j) (m d : ℕ) (f : Poly K) :
    ∃ r q : Poly K, f = r + axis K i m d * q ∧
      r.degreeOf i ≤ d*m ∧ r.degreeOf j ≤ f.degreeOf j := by
  simpa only [univAxis_degree, lift_axis] using divide h (univAxis_ne K m d) f

def pureGrid (K : Type*) [Field K] (m n d : ℕ) : Ideal (Poly K) :=
  Ideal.span {axis K 0 m d, axis K 1 n d}

theorem grid_remainder (m n d : ℕ) (f : Poly K) :
    ∃ r ∈ rect K 0 1 (d*m) (d*n), f-r ∈ pureGrid K m n d := by
  obtain ⟨s, u, he, hs, _⟩ := divide_axis (i := 0) (j := 1) (by decide) m d f
  obtain ⟨r, v, hq, hr, hr'⟩ := divide_axis (i := 1) (j := 0) (by decide) n d s
  refine ⟨r, ⟨hr'.trans hs, hr⟩, Ideal.mem_span_pair.mpr ⟨u, v, ?_⟩⟩
  rw [he, hq]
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
  obtain ⟨u₀, v₀, he⟩ := Ideal.mem_span_pair.mp hmem
  obtain ⟨s, t, hs, h₀, _⟩ := divide_axis (i := 0) (j := 1) (by decide) m d v₀
  let u₁ := u₀+t*B
  have h₁ : u₁ * A = f - s * B := by
    rw [← he, hs]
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

  obtain ⟨u, c, hu, hu₁, hu₀⟩ := divide_axis (i := 1) (j := 0) (by decide) n d u₁
  let v := s+c*A
  have h₂ : u*A+v*B = f := by
    rw [hu] at h₁
    rw [← eq_sub_iff_add_eq.mp h₁]
    unfold v A B
    ring
  refine ⟨u, v, h₂, ⟨by omega, hu₁.trans hb⟩, ?_⟩
  have h₃ : v*B = f-u*A := by rw [← h₂, add_sub_cancel_left]
  have hX : (u*A).degreeOf 0 ≤ a := by
    apply (degreeOf_mul_le _ _ _).trans
    rw [hA'.1]
    omega
  have hY : (u*A).degreeOf 1 ≤ b := by
    apply (degreeOf_mul_le _ _ _).trans
    rw [hA'.2, add_zero]
    exact hu₁.trans hb
  by_cases hz : v = 0
  · simp [rect, hz]
  have hbound (i : Fin 2) (r : ℕ) (hf : f.degreeOf i ≤ r) (h : (u*A).degreeOf i ≤ r) :
      v.degreeOf i ≤ r := by
    have hh := (degreeOf_sub_le i f (u*A)).trans (max_le hf h)
    rw [← h₃, degreeOf_mul_eq hz hB] at hh
    omega
  exact ⟨hbound 0 a hdeg.1 hX, hbound 1 b hdeg.2 hY⟩

end Singmaster.Affine
end
