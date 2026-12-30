module

public import Pascal.Products.Jets

/-!
# Four-coordinate interpolation

The first two coordinates form a rectangular grid. The other two may
depend on the full label. A product of two univariate selectors and two
translated powers realizes each ordinary Taylor basis element.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial

abbrev Exp4 := Fin 4 →₀ ℕ

theorem degree_four (r : Exp4) : r.degree = r 0 + r 1 + r 2 + r 3 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]

theorem singles_four (r : Exp4) :
    Finsupp.single 0 (r 0) + Finsupp.single 1 (r 1) +
      Finsupp.single 2 (r 2) + Finsupp.single 3 (r 3) = r := by
  ext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl <;> simp

theorem powers_four {K : Type*} [CommRing K] (r : Exp4) :
    (X 0 : MvPolynomial (Fin 4) K)^(r 0) * X 1^(r 1) * X 2^(r 2) * X 3^(r 3) =
      monomial r 1 := by
  simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul, singles_four]

/-- The exponents in the ordinary interpolation matrix. -/
def Row (m n J : ℕ) (s : Exp4) : Prop :=
  s 0 < m * (J+1) ∧ s 1 < n * (J+1) ∧ s 2 + s 3 ≤ J

theorem row_of_box {s r : Exp4} {m n J a b : ℕ}
    (ha : a < m * (J+1)) (hb : b < n * (J+1)) (hr : r.degree ≤ J)
    (hs : s ≤ Finsupp.single 0 a + Finsupp.single 1 b +
      Finsupp.single 2 (r 2) + Finsupp.single 3 (r 3)) :
    Row m n J s := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  simp at h0 h1 h2 h3
  rw [degree_four] at hr
  exact ⟨h0.trans_lt ha, h1.trans_lt hb, by omega⟩

/-- Labels vary independently in the first and second coordinates. -/
structure Grid (A B K : Type*) where
  x : A → K
  y : B → K
  u : A × B → K
  v : A × B → K

namespace Grid

variable {A B K : Type*} (g : Grid A B K)

def point (a : A × B) : Fin 4 → K := ![g.x a.1, g.y a.2, g.u a, g.v a]

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [Field K]

private theorem exists_factor {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {x : ι → K} (hx : Function.Injective x) (J : ℕ) (a : ι) (d : ℕ) (j : Fin 4) :
    ∃ f : Polynomial K, f.natDegree < Fintype.card ι * (J+1) ∧
      ∀ b (z : Fin 4 → K), z j = x b →
        Agree J (shift z (inVar j f)) (if b = a then X j ^ d else 0) := by
  obtain ⟨f, hf, he⟩ := exists_taylor hx J (fun b => if b = a then Polynomial.X ^ d else 0)
  refine ⟨f, hf, ?_⟩
  intro b z hz
  rw [shift_inVar, hz]
  simpa only [apply_ite (inVar j), map_pow, inVar_X, map_zero] using
    (agree_inVar j (he b))

/-- A selector for a single center and a single Taylor monomial. -/
theorem exists_selector [DecidableEq A] [DecidableEq B]
    (hx : Function.Injective g.x) (hy : Function.Injective g.y)
    {J : ℕ} (a : A × B) (r : Exp4) (hr : r.degree ≤ J) :
    ∃ F : MvPolynomial (Fin 4) K,
      (∀ s ∈ F.support, Row (Fintype.card A) (Fintype.card B) J s) ∧
      ∀ b, Agree J (shift (g.point b) F) (if b = a then monomial r 1 else 0) := by
  obtain ⟨f, hf, hfx⟩ := exists_factor hx J a.1 (r 0) 0
  obtain ⟨h, hh, hhy⟩ := exists_factor hy J a.2 (r 1) 1
  refine ⟨inVar 0 f * inVar 1 h * (X 2 - C (g.u a))^(r 2) * (X 3 - C (g.v a))^(r 3),
    ?_, ?_⟩
  · intro s hs
    have hbox := (((box_inVar (0 : Fin 4) f).mul (box_inVar 1 h)).mul
      (box_translated_power 2 (g.u a) (r 2))).mul (box_translated_power 3 (g.v a) (r 3))
    exact row_of_box hf hh hr (hbox s hs)
  intro b
  rw [map_mul, map_mul, map_mul]
  have hxy := (hfx b.1 (g.point b) rfl).mul (hhy b.2 (g.point b) rfl)
  have hall := (hxy.mul
    (Agree.refl (shift (g.point b) ((X 2 - C (g.u a))^(r 2))))).mul
    (Agree.refl (shift (g.point b) ((X 3 - C (g.v a))^(r 3))))
  by_cases hb : b = a
  · subst b
    have hu : g.point a 2 = g.u a := rfl
    have hv : g.point a 3 = g.v a := rfl
    simpa only [ite_true, map_pow, map_sub, shift_X, shift_C, hu, hv,
      add_sub_cancel_right, powers_four] using hall
  · rw [ite_eq_right hb]
    by_cases h₁ : b.1 = a.1
    · have h₂ : b.2 ≠ a.2 := fun e => hb (Prod.ext h₁ e)
      simpa only [ite_eq_right h₂, mul_zero, zero_mul] using hall
    · simpa only [ite_eq_right h₁, zero_mul] using hall

end Grid

end Singmaster.Products
