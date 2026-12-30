module

public import Pascal.Affine.Choice
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Rectangular representatives modulo two coprime polynomials

In a good fiber one may subtract a bounded multiple of each equation and
divide by X - z. Multiplication by X - z therefore maps the smaller rectangle's
image onto a set containing it. Finiteness turns this inclusion into equality.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial

variable {K : Type*} [Field K] {i j : Fin 2} {a b c d : ℕ}
  {f g : Poly K} {I : Ideal (Poly K)}

theorem decompose (h : i ≠ j) (z : K)
    (hf : f ∈ I) (hg : g ∈ I) (ha : f.degreeOf i + g.degreeOf i ≤ a)
    (hb : f.degreeOf j + g.degreeOf j ≤ b)
    (hfg : IsCoprime (fiber i z f) (fiber i z g))
    (hdf : (fiber i z f).natDegree = f.degreeOf j)
    (hdg : (fiber i z g).natDegree = g.degreeOf j)
    (hg' : fiber i z g ≠ 0)
    {p : Poly K} (hp : p ∈ rect K i j (a+1) b) :
    ∃ q ∈ rect K i j a b,
      Ideal.Quotient.mk I p = Ideal.Quotient.mk I (X i - C z) * Ideal.Quotient.mk I q := by
  have hbd : (fiber i z f).natDegree + (fiber i z g).natDegree ≤ b := by
    rwa [hdf, hdg]
  obtain ⟨u,v,hu,hv,he⟩ := univ_span hg' hfg hbd (fiber i z p)
    ((fiber_bound h z p).trans hp.2)
  rw [hdf] at hu
  rw [hdg] at hv
  let r := p - (lift j u*f + lift j v*g)
  have hx : r.degreeOf i ≤ a+1 := by
    refine (degreeOf_sub_le _ _ _).trans (max_le hp.1
      ((degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_)
        ((degreeOf_mul_le _ _ _).trans ?_))))
    · rw [(lift_bounds h _).1]
      omega
    · rw [(lift_bounds h _).1]
      omega
  have hy : r.degreeOf j ≤ b := by
    refine (degreeOf_sub_le _ _ _).trans (max_le hp.2
      ((degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_)
        ((degreeOf_mul_le _ _ _).trans ?_))))
    · exact (Nat.add_le_add_right (lift_bounds h u).2 _).trans hu
    · exact (Nat.add_le_add_right (lift_bounds h v).2 _).trans hv
  have hz : fiber i z r = 0 := by
    unfold r
    rw [map_sub, map_add, map_mul, map_mul, fiber_lift h, fiber_lift h, he, sub_self]
  obtain ⟨q,hq,hqr⟩ := div_fiber h z hx hy hz
  refine ⟨q, hq, ?_⟩
  rw [← map_mul, ← hqr, Ideal.Quotient.eq]
  unfold r
  rw [sub_sub_cancel]
  exact I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hg)

theorem lower_step [Finite K] (h : i ≠ j) (z : K)
    (hf : f ∈ I) (hg : g ∈ I) (ha : f.degreeOf i + g.degreeOf i ≤ a)
    (hb : f.degreeOf j + g.degreeOf j ≤ b)
    (hfg : IsCoprime (fiber i z f) (fiber i z g))
    (hdf : (fiber i z f).natDegree = f.degreeOf j)
    (hdg : (fiber i z g).natDegree = g.degreeOf j)
    (hg' : fiber i z g ≠ 0)
    {p : Poly K} (hp : p ∈ rect K i j (a+1) b) :
    ∃ q ∈ rect K i j a b, Ideal.Quotient.mk I q = Ideal.Quotient.mk I p := by
  let π := Ideal.Quotient.mk I
  let S := π '' (rect K i j a b)
  let T : (Poly K ⧸ I) → (Poly K ⧸ I) := fun x => π (X i - C z) * x
  have hs : S.Finite := (rect_finite h a b).image π
  have hw (r : Poly K) (hr : r ∈ rect K i j (a+1) b) : π r ∈ T '' S := by
    obtain ⟨q,hq,he⟩ := decompose h z hf hg ha hb hfg hdf hdg hg' hr
    exact ⟨π q, ⟨q,hq,rfl⟩, he.symm⟩
  have hsub : S ⊆ T '' S := by
    rintro _ ⟨r,hr,rfl⟩
    exact hw r ⟨Nat.le_succ_of_le hr.1,hr.2⟩
  have he : S = T '' S :=
    Set.eq_of_subset_of_ncard_le hsub (Set.ncard_image_le hs) (hs.image T)
  have hp' := hw p hp
  rw [← he] at hp'
  exact hp'


theorem lower_axis [Fintype K] (h : i ≠ j) (hf : f ≠ 0) (hg : g ≠ 0)
    (hcop : IsRelPrime f g) (hmf : f ∈ I) (hmg : g ∈ I)
    (hsize : f.degreeOf i * g.degreeOf j + f.degreeOf j * g.degreeOf i +
      f.degreeOf i + g.degreeOf i < Fintype.card K)
    (ha : f.degreeOf i + g.degreeOf i ≤ a)
    (hb : f.degreeOf j + g.degreeOf j ≤ b)
    (p : Poly K) (hp : p.degreeOf j ≤ b) :
    ∃ q ∈ rect K i j a b, Ideal.Quotient.mk I q = Ideal.Quotient.mk I p := by
  obtain ⟨z,_,hdf,hg',hdg,hfg⟩ := exists_good_fiber h hf hg hcop hsize
  have aux (n : ℕ) (p : Poly K) (hx : p.degreeOf i ≤ a+n) (hy : p.degreeOf j ≤ b) :
      ∃ q ∈ rect K i j a b, Ideal.Quotient.mk I q = Ideal.Quotient.mk I p := by
    induction n generalizing p with
    | zero => exact ⟨p, ⟨hx,hy⟩, rfl⟩
    | succ n ih =>
      obtain ⟨s,hs,he⟩ := lower_step (p := p) h z hmf hmg
        (ha.trans (Nat.le_add_right _ n)) hb hfg hdf hdg hg' ⟨hx,hy⟩
      obtain ⟨q,hq,he'⟩ := ih s hs.1 hs.2
      exact ⟨q,hq,he'.trans he⟩
  exact aux (p.degreeOf i) p (Nat.le_add_left _ _) hp

/-- A rectangular representative for the quotient by any ideal containing the pair. -/
theorem representative_of_mem [Fintype K] (h : i ≠ j) (hf : f ≠ 0) (hg : g ≠ 0)
    (hcop : IsRelPrime f g) (hmf : f ∈ I) (hmg : g ∈ I)
    (hfa : f.degreeOf i ≤ a) (hfb : f.degreeOf j ≤ b)
    (hgc : g.degreeOf i ≤ c) (hgd : g.degreeOf j ≤ d)
    (hcard : a*d + b*c + a+b+c+d < Fintype.card K) (p : Poly K) :
    ∃ q : Poly K, q.degreeOf i ≤ a+c ∧ q.degreeOf j ≤ b+d ∧ p-q ∈ I := by
  have hfg := Nat.add_le_add (Nat.mul_le_mul hfa hgd) (Nat.mul_le_mul hfb hgc)
  have hci : f.degreeOf i * g.degreeOf j + f.degreeOf j * g.degreeOf i +
      f.degreeOf i + g.degreeOf i < Fintype.card K := by omega
  have hcj : f.degreeOf j * g.degreeOf i + f.degreeOf i * g.degreeOf j +
      f.degreeOf j + g.degreeOf j < Fintype.card K := by omega
  have hai := Nat.add_le_add hfa hgc
  have haj := Nat.add_le_add hfb hgd
  obtain ⟨s,hs,he⟩ := lower_axis h hf hg hcop hmf hmg hci hai
    (haj.trans (le_max_left _ (p.degreeOf j))) p (le_max_right _ _)
  obtain ⟨q,hq,he'⟩ := lower_axis h.symm hf hg hcop hmf hmg hcj haj hai s hs.1
  exact ⟨q, hq.2, hq.1, Ideal.Quotient.eq.mp (he'.trans he).symm⟩

theorem representative [Fintype K] (hf : f ≠ 0) (hg : g ≠ 0)
    (hcop : IsRelPrime f g) (hfa : f.degreeOf 0 ≤ a) (hfb : f.degreeOf 1 ≤ b)
    (hgc : g.degreeOf 0 ≤ c) (hgd : g.degreeOf 1 ≤ d)
    (hcard : a*d + b*c + a+b+c+d < Fintype.card K) (p : Poly K) :
    ∃ q : Poly K, q.degreeOf 0 ≤ a+c ∧ q.degreeOf 1 ≤ b+d ∧ p-q ∈ Ideal.span {f,g} :=
  representative_of_mem (by decide) hf hg hcop (Ideal.subset_span (by simp))
    (Ideal.subset_span (by simp)) hfa hfb hgc hgd hcard p

end Singmaster.Affine

