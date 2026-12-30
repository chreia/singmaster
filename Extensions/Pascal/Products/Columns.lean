module

public import Pascal.Products.Selectors

/-!
# Independence of the ordinary Taylor columns

A relation can be tested on any polynomial supported on the allowed rows.
Test it on a selector for a nonzero coefficient of maximal total order.
Multiplication by a polynomial that is nonzero at the centers leaves a
single nonzero term in this test.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial

abbrev Jet (J : ℕ) := {r : Exp4 // r.degree ≤ J}

noncomputable instance jetFintype (J : ℕ) : Fintype (Jet J) :=
  (Finsupp.finite_of_degree_le J).fintype

namespace Grid

variable {A B K : Type*} (g : Grid A B K)

/-- Columns with a common polynomial multiplier H on the given monomial rows. -/
noncomputable def columns [CommRing K] (J : ℕ) (H : MvPolynomial (Fin 4) K) (rows : Exp4 → Prop)
    (i : (A × B) × Jet J) (s : Subtype rows) : K :=
  (shift (g.point i.1) (H * monomial s.1 1)).coeff i.2.1

variable [Field K] {J : ℕ} {H : MvPolynomial (Fin 4) K} {rows : Exp4 → Prop}

theorem test_relation {S : Finset ((A × B) × Jet J)} {c : (A × B) × Jet J → K}
    (hc : ∑ i ∈ S, c i • g.columns J H rows i = 0)
    {F : MvPolynomial (Fin 4) K} (hF : ∀ s ∈ F.support, rows s) :
    ∑ i ∈ S, c i * (shift (g.point i.1) (H * F)).coeff i.2.1 = 0 := by
  classical
  have hm (s : Exp4) (hs : s ∈ F.support) :
      ∑ i ∈ S, c i * (shift (g.point i.1) (H * monomial s 1)).coeff i.2.1 = 0 := by
    have h := congrFun hc ⟨s, hF s hs⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, columns] using h
  have he : F = ∑ s ∈ F.support, C (F.coeff s) * monomial s 1 := by
    simp only [C_mul_monomial, mul_one, support_sum_monomial_coeff]
  have ht (i : (A × B) × Jet J) :
      c i * (shift (g.point i.1) (H * F)).coeff i.2.1 =
        ∑ s ∈ F.support, F.coeff s *
          (c i * (shift (g.point i.1) (H * monomial s 1)).coeff i.2.1) := by
    conv_lhs => rw [he]
    rw [Finset.mul_sum, map_sum, coeff_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_left_comm H, map_mul, shift_C, coeff_C_mul, mul_left_comm]
  rw [Finset.sum_congr rfl (fun i _ => ht i), Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  rw [← Finset.mul_sum, hm s hs, mul_zero]

private theorem selector_test [DecidableEq A] [DecidableEq B]
    {i j : (A × B) × Jet J} {F : MvPolynomial (Fin 4) K}
    (hf : ∀ b, Agree J (shift (g.point b) F)
      (if b = i.1 then monomial i.2.1 1 else 0))
    (hd : j.2.1.degree ≤ i.2.1.degree) :
    (shift (g.point j.1) (H * F)).coeff j.2.1 =
      if j = i then eval (g.point i.1) H else 0 := by
  classical
  rw [map_mul, ((Agree.refl _).mul (hf j.1)) j.2.1 j.2.2]
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left (rfl : i.1 = i.1), ite_eq_left (rfl : i = i), coeff_mul_monomial', ite_eq_left (le_refl _),
      tsub_self, mul_one]
    exact constantCoeff_shift _ _
  rw [ite_eq_right hji]
  by_cases hlabel : j.1 = i.1
  · rw [ite_eq_left hlabel, coeff_mul_monomial', ite_eq_right]
    intro hle
    have hne : i.2.1 ≠ j.2.1 := fun h => hji (Prod.ext hlabel (Subtype.ext h.symm))
    exact (Finsupp.degree_strictMono (lt_of_le_of_ne hle hne)).not_ge hd
  · simp [hlabel]

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem columns_independent (hx : Function.Injective g.x) (hy : Function.Injective g.y)
    (hH : ∀ a, eval (g.point a) H ≠ 0)
    (hrows : ∀ s, Row (Fintype.card A) (Fintype.card B) J s → rows s) :
    LinearIndependent K (g.columns J H rows) := by
  classical
  apply linearIndependent_iff'.mpr
  intro S c hc k hk
  by_contra hck
  let T := S.filter (fun i => c i ≠ 0)
  have ht : T.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hck⟩⟩
  obtain ⟨i, hi, hmax⟩ := T.exists_max_image (fun i => i.2.1.degree) ht
  obtain ⟨hiS, hci⟩ := Finset.mem_filter.mp hi
  obtain ⟨F, hF, hf⟩ := g.exists_selector hx hy i.1 i.2.1 i.2.2
  have hzero := g.test_relation hc (F := F) (fun s hs => hrows s (hF s hs))
  rw [Finset.sum_eq_single_of_mem i hiS] at hzero
  · rw [g.selector_test (i := i) (j := i) hf (le_refl _), ite_eq_left (rfl : i = i)] at hzero
    exact mul_ne_zero hci (hH i.1) hzero
  · intro j hj hji
    by_cases hcj : c j = 0
    · rw [hcj, zero_mul]
    have hd := hmax j (Finset.mem_filter.mpr ⟨hj, hcj⟩)
    rw [g.selector_test (i := i) (j := j) hf hd, ite_eq_right hji, mul_zero]

/-- The ordinary interpolation matrix itself has full column rank. -/
theorem interpolation_independent (hx : Function.Injective g.x) (hy : Function.Injective g.y)
    (J : ℕ) :
    LinearIndependent K (g.columns J 1 (Row (Fintype.card A) (Fintype.card B) J)) :=
  g.columns_independent hx hy (by simp) (fun _ => id)

end Grid

end Singmaster.Products
