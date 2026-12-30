module

public import Pascal.Elimination.Span
public import Pascal.Contact.Main

/-!
# A three-row determinant followed by ordinary differentiation

A determinant eliminates the two upper slots. After raising the resulting
nonzero base polynomial to the 76th power, at most p-1 derivatives in
each base variable leave an eliminant supported on p-divisible powers.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Contact.Plain

open Slot MvPolynomial Elimination

variable {K : Type*} [CommRing K] {p m n A B d r : ℕ}
    {a b : Slot} {f g h u : Poly K} {T : Point K → Prop}

theorem upper_zero (h : Control p m n 0 A f) (t : Slot) (ht : t = z ∨ t = w) :
    pderiv t f = 0 := by
  have hu := iter_zero_of_cap (d := 1) (f := f) t (fun j hj => by
    have := h.supports hj
    rcases ht with rfl | rfl <;> omega)
  simpa using hu

variable [Fact p.Prime] [CharP K p]

/-- Eliminate one linear upper coordinate, retaining all previously eliminated slots. -/
theorem drop [IsDomain K] (hr : Row a b) (hf : f ≠ 0) (h : Span p m n 1 A B r T f) :
    ∃ g, g ≠ 0 ∧ Span p m n 1 A (B+A+B) (r-1) T g ∧ pderiv b g = 0 ∧
      ∀ t, t = z ∨ t = w → pderiv t f = 0 → pderiv t g = 0 := by
  by_cases he : pderiv b f = 0
  · exact ⟨f, hf, h.mono (by omega) (by omega), he, fun _ _ h => h⟩
  have hu := h.degree.linear hr
  have hzero := upper_zero hu
  have hb := hzero b (by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  have hn := step_ne_zero (p := p) a he hb rfl
  refine ⟨_, hn, ((h.deriv hr).times hu).minus
    ((h.times (hu.deriv hr)).mono le_rfl (by omega)), ?_, ?_⟩
  · have hab : a ≠ b := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rw [step_comm p b hab hb, step_self]
  intro t ht hh
  have hat : a ≠ t := by
    rcases ht with rfl | rfl
    · exact hr.base_ne.1
    · exact hr.base_ne.2
  rw [step_comm p b hat (hzero _ ht), hh, step_zero]

private def triple (p : ℕ) (b c f : Poly K) : Poly K :=
  step p x z c b * D p x z (D p x z f)
    - (c * D p x z (D p x z b) - D p x z (D p x z c) * b) * D p x z f
    + (D p x z c * D p x z (D p x z b) - D p x z (D p x z c) * D p x z b) * f

omit [CharP K p] [Fact p.Prime] in
private theorem double_step (b c f : Poly K) :
    step p x z (step p x z c b) (step p x z c f) = c * triple p b c f := by
  have sub (u v : Poly K) : D p x z (u-v) = D p x z u - D p x z v := by
    simp only [D, map_sub, mul_sub]
    ring
  simp only [triple, step, sub, D_mul]
  ring

/-- The two cross coefficients either give a single nonzero subtraction
or a nonzero three-row determinant. The determinant has only two rows of
base coefficients and the remaining row contributes the local order. -/
theorem eliminate [IsDomain K] (hf : f ≠ 0) (h : Local p m n 1 3 r T f) :
    ∃ u, u ≠ 0 ∧ Span p m n 1 3 6 (r-1-1) T u ∧ pderiv z u = 0 ∧ pderiv w u = 0 := by
  have hr : Row x z := Or.inl ⟨rfl, rfl⟩
  have hs : Row y w := Or.inr ⟨rfl, rfl⟩
  by_cases hn : pderiv z f = 0
  · obtain ⟨u, hu, hu₁, hw, keep⟩ := drop hs hf (Span.self (B := 0) h)
    exact ⟨u, hu, hu₁.mono (by decide) (by omega), keep z (Or.inl rfl) hn, hw⟩
  let b := pderiv z f
  let c := pderiv w f
  have hb : Control p m n 0 3 b := h.degree.linear hr
  have hc : Control p m n 0 3 c := h.degree.linear hs
  have hbz := upper_zero hb z (Or.inl rfl)
  have hbw := upper_zero hb w (Or.inr rfl)
  have hcz := upper_zero hc z (Or.inl rfl)
  have hcw := upper_zero hc w (Or.inr rfl)
  by_cases he : step p x z c b = 0
  · refine ⟨_, step_ne_zero x hn hbz rfl, ((Span.self (B := 0) (h.deriv hr)).times hb).mono
      (by decide) (by omega) |>.minus (((Span.self (B := 0) h).times (hb.deriv hr)).mono
        (by decide) (by omega)), ?_, ?_⟩
    · rw [step_comm p z (by decide : x ≠ z) hbz, step_self]
    rw [step_comm p z (by decide : x ≠ w) hbw]
    change step p x z b c = 0
    rw [step] at he ⊢
    rw [mul_comm b, mul_comm (D _ _ _ b), sub_eq_zero]
    exact (sub_eq_zero.mp he).symm
  have hn' : c ≠ 0 := by
    intro hz
    simp [step, hz, D] at he
  have hz : pderiv z (step p x z c f) = step p x z c b :=
    step_comm p z (by decide : x ≠ z) hcz _
  have hw : pderiv w (step p x z c f) = 0 := by
    rw [step_comm p z (by decide : x ≠ w) hcw, step_self]
  have hm : Control p m n 0 6 (step p x z c b) :=
    (hc.times (hb.deriv hr)).minus ((hc.deriv hr).times hb)
  have hmz := upper_zero hm z (Or.inl rfl)
  have hmw := upper_zero hm w (Or.inr rfl)
  have kill (s : Slot) (hx : x ≠ s) (hc₀ : pderiv s c = 0)
      (hm₀ : pderiv s (step p x z c b) = 0)
      (hh : step p x z (step p x z c b) (pderiv s (step p x z c f)) = 0) :
      pderiv s (triple p b c f) = 0 := by
    rw [← step_comm p z hx hm₀, double_step, pderiv_mul, hc₀, zero_mul, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn'
  have hu := step_ne_zero x he hmz hz
  rw [double_step] at hu
  refine ⟨_, right_ne_zero_of_mul hu, ?_,
    kill z (by decide) hcz hmz (by rw [hz, step_self]),
    kill w (by decide) hcw hmw (by rw [hw, step_zero])⟩
  have hb' := hb.deriv hr
  have hc' := hc.deriv hr
  have hb'' := hb'.deriv hr
  have hc'' := hc'.deriv hr
  exact (((Span.self (B := 0) ((h.deriv hr).deriv hr)).times hm).minus
    ((Span.self (B := 0) ((h.deriv hr).mono (by omega))).times
      ((hc.times hb'').minus (hc''.times hb)))).plus
    ((Span.self (B := 0) (h.mono (by omega))).times ((hc'.times hb'').minus (hc''.times hb')))


omit [CharP K p] [Fact p.Prime] in
private theorem last (a : Slot) (hf : f ≠ 0) (hd : (pderiv a)^[d] f = 0) :
    ∃ i < d, (pderiv a)^[i] f ≠ 0 ∧ pderiv a ((pderiv a)^[i] f) = 0 := by
  induction d with
  | zero => exact (hf hd).elim
  | succ d ih =>
    by_cases h : (pderiv a)^[d] f = 0
    · obtain ⟨i, hi, hu⟩ := ih h
      exact ⟨i, by omega, hu⟩
    · exact ⟨d, Nat.lt_succ_self _, h, by rwa [Function.iterate_succ_apply'] at hd⟩

omit [CharP K p] [Fact p.Prime] in
private theorem preserve_killed (a : Slot) (i : ℕ) (t : Slot) (ht : pderiv t g = 0) :
    pderiv t ((pderiv a)^[i] g) = 0 := by
  rw [((commute_pderiv t a).iterate_right i).eq, ht, Function.iterate_fixed (map_zero (pderiv a))]

theorem finish_row (hr : Row a b) (hg : g ≠ 0) (hb : pderiv b g = 0)
    (hc : Span p m n d A B r T g) :
    ∃ v, v ≠ 0 ∧ Span p m n d A B (r-p) T v ∧
      pderiv a v = 0 ∧ ∀ t, pderiv t g = 0 → pderiv t v = 0 := by
  obtain ⟨i, hi, hnz, hzero⟩ := last a hg (iter_prime_zero (p := p) a g)
  have full (j : ℕ) : Span p m n d A B (r-j) T ((pderiv a)^[j] g) := by
    induction j with
    | zero => exact hc
    | succ j ih =>
      have he : D p a b ((pderiv a)^[j] g) = (pderiv a)^[j+1] g := by
        rw [Function.iterate_succ_apply', D, preserve_killed a j b hb, mul_zero, sub_zero]
      rw [← he, ← Nat.sub_sub]
      exact ih.deriv hr
  exact ⟨_, hnz, (full i).mono le_rfl (by omega), hzero, preserve_killed a i⟩

/-- The determinant triples the joint row budget. Taking the power
before the last derivatives limits their total loss of order to at most 2p. -/
theorem reduce [IsDomain K] (hp : 10000 ≤ p) (hf : f ≠ 0) (h : Local p m n 1 3 (L p) T f) :
    ∃ v, v ≠ 0 ∧ Control p m n 0 684 v ∧
      Span p m n 76 228 456 (239*p) T v ∧ ∀ t, pderiv t v = 0 := by
  have hr : Row x z := Or.inl ⟨rfl, rfl⟩
  have hs : Row y w := Or.inr ⟨rfl, rfl⟩
  obtain ⟨u, hu, hu₁, hz, hw⟩ := eliminate hf h
  have clear (t : Slot) (ht : pderiv t u = 0) : pderiv t (u^76) = 0 := by
    rw [pderiv_pow, ht, mul_zero]
  obtain ⟨v, hv, hv₁, hx, keep'⟩ := finish_row hr (pow_ne_zero 76 hu)
    (clear z hz) (hu₁.power 76)
  obtain ⟨b, hb, hb₁, hy, keep''⟩ := finish_row hs hv (keep' w (clear w hw)) hv₁
  have hz' := keep'' z (keep' z (clear z hz))
  have hw' := keep'' w (keep' w (clear w hw))
  refine ⟨b, hb, hb₁.degree.ctrl.pure (by norm_num; omega) hz' hw',
    hb₁.mono le_rfl (by unfold L; omega), ?_⟩
  intro t
  cases t with
  | x => exact keep'' x hx
  | y => exact hy
  | z => exact hz'
  | w => exact hw'

end Singmaster.Contact.Plain
end
