module

public import Pascal.Affine.Fiber
public import Pascal.Affine.Eliminant

/-!
# A good fiber of a coprime pair over a finite field
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial

variable {K : Type*} [Field K] {i j : Fin 2} {b : ℕ}

theorem point_avoiding [Fintype K] {p : Polynomial K} (hp : p ≠ 0)
    (hc : p.natDegree < Fintype.card K) : ∃ x : K, p.eval x ≠ 0 := by
  classical
  by_contra! hall
  have he : p.roots.toFinset = Finset.univ := by
    ext x
    simpa only [Multiset.mem_toFinset, Finset.mem_univ, iff_true,
      Polynomial.mem_roots hp] using (show p.IsRoot x from hall x)
  have hl := p.roots.toFinset_card_le.trans p.card_roots'
  rw [he, Finset.card_univ] at hl
  exact hc.not_ge hl

theorem unit_of_degree_zero {p : Polynomial K} (hp : p ≠ 0) (hd : p.natDegree = 0) :
    IsUnit p := by
  have he := Polynomial.eq_C_of_natDegree_eq_zero hd
  rw [he] at hp ⊢
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hp))

theorem exists_good_fiber [Fintype K] (h : i ≠ j) {f g : Poly K}
    (hf : f ≠ 0) (hg : g ≠ 0) (hcop : IsRelPrime f g)
    (hsize : f.degreeOf i * g.degreeOf j + f.degreeOf j * g.degreeOf i +
      f.degreeOf i + g.degreeOf i < Fintype.card K) :
    ∃ z : K,
      fiber i z f ≠ 0 ∧ (fiber i z f).natDegree = f.degreeOf j ∧
      fiber i z g ≠ 0 ∧ (fiber i z g).natDegree = g.degreeOf j ∧
      IsCoprime (fiber i z f) (fiber i z g) := by
  let n := f.degreeOf i * g.degreeOf j + f.degreeOf j * g.degreeOf i
  have he : ∃ R : Polynomial K, R ≠ 0 ∧ R.natDegree ≤ n ∧
      ∀ z, R.eval z ≠ 0 → 0 < f.degreeOf j → 0 < g.degreeOf j →
      IsCoprime (fiber i z f) (fiber i z g) := by
    by_cases hb : 0 < f.degreeOf j
    · by_cases hd : 0 < g.degreeOf j
      · obtain ⟨u,v,hne,hx,hy⟩ := eliminant h hf hg hcop rfl rfl rfl rfl hb hd
        let P := f*u+g*v
        refine ⟨(iter i P).coeff (P.degreeOf j), iter_top_ne h hne,
          (iter_coeff_bound h _ _).trans hx, ?_⟩
        intro z hz _ _
        obtain ⟨h₀,h₁⟩ := fiber_degree h z hz
        have hl : IsUnit (fiber i z P) := unit_of_degree_zero h₀ (h₁.trans hy)
        obtain ⟨s,hs⟩ := hl.exists_left_inv
        refine ⟨s * fiber i z u, s * fiber i z v, ?_⟩
        rw [← hs]
        unfold P
        rw [map_add, map_mul, map_mul]
        ring
      · exact ⟨1,one_ne_zero,by simp,fun _ _ _ h₀ => (hd h₀).elim⟩
    · exact ⟨1,one_ne_zero,by simp,fun _ _ h₀ => (hb h₀).elim⟩
  obtain ⟨R, hR, hn, hgood⟩ := he
  let f₀ := (iter i f).coeff (f.degreeOf j)
  let g₀ := (iter i g).coeff (g.degreeOf j)
  have hf₀ : f₀ ≠ 0 := iter_top_ne h hf
  have hg₀ : g₀ ≠ 0 := iter_top_ne h hg
  have hdeg : (R*f₀*g₀).natDegree < Fintype.card K := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hR hf₀) hg₀,
      Polynomial.natDegree_mul hR hf₀]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add hn
      (iter_coeff_bound h f _)) (iter_coeff_bound h g _)) hsize
  obtain ⟨z,hz⟩ := point_avoiding (mul_ne_zero (mul_ne_zero hR hf₀) hg₀) hdeg
  rw [Polynomial.eval_mul, Polynomial.eval_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hz
  obtain ⟨hf',hdf⟩ := fiber_degree h z (f := f) hz.1.2
  obtain ⟨hg',hdg⟩ := fiber_degree h z (f := g) hz.2
  refine ⟨z,hf',hdf,hg',hdg,?_⟩
  rcases Nat.eq_zero_or_pos (f.degreeOf j) with h₀ | h₀
  · obtain ⟨s,hs⟩ := (unit_of_degree_zero hf' (hdf.trans h₀)).exists_left_inv
    exact ⟨s,0,by rw [zero_mul,add_zero,hs]⟩
  rcases Nat.eq_zero_or_pos (g.degreeOf j) with h₁ | h₁
  · obtain ⟨s,hs⟩ := (unit_of_degree_zero hg' (hdg.trans h₁)).exists_left_inv
    exact ⟨0,s,by rw [zero_mul,zero_add,hs]⟩
  exact hgood z hz.1.1 h₀ h₁

theorem univ_span {f g : Polynomial K} (hg : g ≠ 0) (hc : IsCoprime f g)
    (hb : f.natDegree + g.natDegree ≤ b) (p : Polynomial K) (hp : p.natDegree ≤ b) :
    ∃ U V : Polynomial K,
      U.natDegree + f.natDegree ≤ b ∧ V.natDegree + g.natDegree ≤ b ∧ p = U*f+V*g := by
  have hf : ∃ U V : Polynomial K, U.natDegree + f.natDegree ≤ b ∧ p = U*f + V*g := by
    by_cases h₀ : g.natDegree = 0
    · obtain ⟨s, hs⟩ := (unit_of_degree_zero hg h₀).exists_left_inv
      refine ⟨0,p*s,by rw [Polynomial.natDegree_zero]; omega,?_⟩
      rw [zero_mul, zero_add, mul_assoc, hs, mul_one]
    obtain ⟨u,v,h⟩ := hc
    refine ⟨(p*u)%g,p*v + f*((p*u)/g),?_,?_⟩
    · have hm := Polynomial.natDegree_mod_lt (p*u) h₀
      omega
    · rw [EuclideanDomain.mod_eq_sub_mul_div]
      calc
        p = p * (u*f+v*g) := by rw [h,mul_one]
        _ = _ := by ring
  obtain ⟨U,V,hU,he⟩ := hf
  refine ⟨U,V,hU,?_,he⟩
  by_cases hv : V = 0
  · rw [hv, Polynomial.natDegree_zero]
    omega
  have hd : (V*g).natDegree ≤ b := by
    rw [show V*g = p-U*f by rw [he,add_sub_cancel_left]]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le hp (Polynomial.natDegree_mul_le.trans hU))
  rwa [Polynomial.natDegree_mul hv hg] at hd

end Singmaster.Affine

