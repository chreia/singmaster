module

public import Pascal.Contact.Degree

/-!
# Determinant contact at all marks

For two growing intervals it suffices to prescribe a common determinant power
in the triangle of low base exponents at every translated origin. Multiplication
by this determinant has no kernel and stays inside the triangle.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {p m n h₁ h₂ : ℕ} {K R : Type*} [CommRing K] [CommRing R]

noncomputable def detPoly (p : ℕ) : Poly K := X x ^ p * X w - X y ^ p * X z

theorem eval_det (φ : K →+* R) (p : ℕ) (u : Point R) :
    eval₂Hom φ u (detPoly p) = u x ^ p * u w - u y ^ p * u z := by
  simp [detPoly]

theorem det_ne_zero [Nontrivial K] (p : ℕ) : (detPoly p : Poly K) ≠ 0 := by
  intro he
  have h := eval_det (RingHom.id K) p (point 1 0 0 1)
  rw [he] at h
  simp [point] at h

theorem det_cap (θ : Point ℕ) (p d : ℕ) (h : θ x*p+θ w ≤ d) (h' : θ y*p+θ z ≤ d) :
    Cap θ d (detPoly p : Poly K) := by
  have hx := ((Cap.var_bound (K := K) θ x).power p).times (Cap.var_bound θ w)
  have hy := ((Cap.var_bound (K := K) θ y).power p).times (Cap.var_bound θ z)
  exact (hx.mono h).minus (hy.mono h')

theorem grid_in_box {b d : ℕ} (a : Grid b d → K) : InBox b d (encode gridExp a) := by
  intro e he
  obtain ⟨i, hi⟩ := encode_support (e := gridExp) (a := a) (j := e) he
  rw [hi]
  exact ⟨triangular i.1, i.2.1.isLt, i.2.2.isLt⟩

theorem det_in_box (hp : 0 < p) (a : Free p → K) :
    InBox (400*p) 3200 ((detPoly p)^200 * encode gridExp a) := by
  have free : InBox (200*p-1+1) (2999+1) (encode gridExp a) := by
    rw [show 200*p-1+1 = 200*p by omega]
    exact grid_in_box a
  obtain ⟨hb, hz, hw⟩ := box_caps.mp free
  rw [show 400*p = (400*p - 1)+1 by omega]
  apply (box_caps (a := 400*p-1) (b := 3199)).mpr
  have db : Cap (point 1 1 0 0) p (detPoly p : Poly K) :=
    det_cap _ p p (by simp [point]) (by simp [point])
  have dz : Cap (point 0 0 1 0) 1 (detPoly p : Poly K) :=
    det_cap _ p 1 (by simp [point]) (by simp [point])
  have dw : Cap (point 0 0 0 1) 1 (detPoly p : Poly K) :=
    det_cap _ p 1 (by simp [point]) (by simp [point])
  exact ⟨((db.power 200).times hb).mono (by omega),
    (dz.power 200).times hz, (dw.power 200).times hw⟩

/-- A freely chosen coefficient list supplies a determinant multiple in the low triangle. -/
noncomputable def save (p : ℕ) : (Free p → K) →+ (Low p → K) :=
  AddMonoidHom.mk' (fun a => truncate (400*p) 3200 ((detPoly p)^200 * encode gridExp a))
    (by intro a b; rw [map_add, mul_add, map_add])

theorem save_inj [IsDomain K] (hp : 0 < p) : Function.Injective (save (K := K) p) := by
  intro a b h
  have he := truncate_ext (det_in_box hp a) (det_in_box hp b) h
  have he' := mul_left_cancel₀ (pow_ne_zero 200 (det_ne_zero p)) he
  exact encode_inj gridExp_inj he'

noncomputable def lowTranslate (p : ℕ) (marks : Marks h₁ h₂ → Point K) :
    (Source p h₁ h₂ → K) →+ (Marks h₁ h₂ → Low p → K) :=
  AddMonoidHom.mk' (fun a j => truncate (400*p) 3200 (translate p (marks j) (encode sourceExp a)))
    (by intro a b; funext j; simp only [map_add, Pi.add_apply])

set_option maxRecDepth 4096 in
theorem exists_truncated [IsDomain K] [Fintype K]
    (hp : 0 < p) (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    (h₁p : 0 < h₁) (h₂p : 0 < h₂) (hh₁ : 50*h₁ ≤ 51*m) (hh₂ : 50*h₂ ≤ 51*n)
    (marks : Marks h₁ h₂ → Point K) :
    ∃ f : Poly K, f ≠ 0 ∧ Bounds p m n f ∧ ∀ j, ∃ a : Free p → K,
      truncate (400*p) 3200 (translate p (marks j) f) =
      truncate (400*p) 3200 ((detPoly p)^200 * encode gridExp a) := by
  obtain ⟨c, hc, h⟩ := auxiliary (slots hp h₁p h₂p) (lowTranslate p marks) (save p)
    (save_inj hp)
  refine ⟨encode sourceExp c, ?_, source_bounds hm hn hh₁ hh₂ c, h⟩
  intro he
  exact hc ((encode_inj sourceExp_inj) (he.trans (map_zero (encode sourceExp)).symm))

/-- Joint multiplication contributes two Frobenius powers of the base. -/
theorem determinant (p : ℕ) (g h u v r s : R) :
    (g*u)^p * (g^p*s+v^p*h) - (g*v)^p * (g^p*r+u^p*h) =
      g^(2*p) * (u^p*s-v^p*r) := by
  rw [mul_pow, mul_pow, two_mul, pow_add]
  ring

theorem det_dvd (φ : K →+* R) (p : ℕ) (g h : R) (u : Point R) (f : Poly K) :
    g^(400*p) ∣ eval₂Hom φ (mul p g h u) ((detPoly p)^200*f) := by
  rw [map_mul, map_pow, eval_det]
  simp only [mul, point]
  rw [determinant, mul_pow, ← pow_mul, show 2*p*200 = 400*p by omega]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem high_dvd (φ : K →+* R) (p : ℕ) (g h : R) (u : Point R) (f : Poly K) (k : ℕ)
    (hf : ∀ i ∈ f.support, k ≤ i x + i y) :
    g^k ∣ eval₂Hom φ (mul p g h u) f := by
  rw [← support_sum_monomial_coeff f, map_sum]
  apply Finset.dvd_sum
  intro i hi
  rw [monomial_eval]
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow g (hf i hi))
  rw [pow_add]
  apply mul_dvd_mul
  · exact pow_dvd_pow_of_dvd (dvd_mul_right g (u x)) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_right g (u y)) _) _

private theorem high_remainder {f r : Poly K}
    (hf : Bounds p m n f) (hr : InBox (400*p) 3200 r)
    (h : truncate (400*p) 3200 f = truncate (400*p) 3200 r) :
    ∀ e ∈ (f-r).support, 400*p ≤ e x + e y := by
  intro e he
  by_contra! hlt
  have pos : e z < 3200 ∧ e w < 3200 := by
    rcases Finset.mem_union.mp (support_sub Slot f r he) with h' | h'
    · exact ⟨(hf e h').1, (hf e h').2.1⟩
    · exact (hr e h').2
  obtain ⟨i, rfl⟩ := gridExp_surj hlt pos.1 pos.2
  exact mem_support_iff.mp he (by simp only [coeff_sub, sub_eq_zero]; exact congrFun h i)

/-- The untranslated polynomial vanishes to order 400p on every marked common-factor
substitution. This identity holds over every commutative target ring. -/
def Primary (p : ℕ) (a : Point K) (f : Poly K) : Prop :=
  ∀ {R : Type} [CommRing R] (φ : K →+* R) (g h : R) (u : Point R),
    g^(400*p) ∣ eval₂Hom φ (add p (φ ∘ a) (mul p g h u)) f

theorem exists_primary [IsDomain K] [Fintype K]
    (hp : 0 < p) (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    (h₁p : 0 < h₁) (h₂p : 0 < h₂) (hh₁ : 50*h₁ ≤ 51*m) (hh₂ : 50*h₂ ≤ 51*n)
    (marks : Marks h₁ h₂ → Point K) :
    ∃ f : Poly K, f ≠ 0 ∧ Bounds p m n f ∧ ∀ j, Primary p (marks j) f := by
  obtain ⟨f, hf, hb, hj⟩ := exists_truncated hp hm hn h₁p h₂p hh₁ hh₂ marks
  refine ⟨f, hf, hb, ?_⟩
  intro j R _ φ g h u
  obtain ⟨a, ha⟩ := hj j
  have hrest := high_remainder (hb.translated (marks j)) (det_in_box hp a) ha
  have hdiv := high_dvd φ p g h u _ _ hrest
  rw [map_sub, eval_translate] at hdiv
  exact (dvd_sub_left (det_dvd φ p g h u (encode gridExp a))).mp hdiv

end Singmaster.Contact

