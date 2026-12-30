module

public import Pascal.Graph.Components

/-!
# Degree bounds for the universal quotients

The substitution (G,GY) adds the weight in the second pair to the weight
in the first pair. It preserves both the second-pair bound and the total
positive exponent. Division by a pure monomial cannot increase these costs.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Slot MvPolynomial

variable {p a b e d m n : ℕ} {K : Type*} [CommRing K] {F G : Poly K}

def wt₁ (p : ℕ) : Point ℕ := point 1 0 p 0
def wtPos : Point ℕ := point 0 0 1 1

def Rect (p a b : ℕ) (F : Poly K) : Prop :=
  Cap (wt₁ p) a F ∧ Cap (wt₂ p) b F ∧ Cap wtPos 6398 F

@[simp] theorem wt₁_cost (p : ℕ) (i : Exponent) : cost (wt₁ p) i = i x + p*i z := by
  simp [wt₁, cost, point]

@[simp] theorem wt₂_cost (p : ℕ) (i : Exponent) : cost (wt₂ p) i = i y + p*i w := by
  simp [wt₂, cost, point]

@[simp] theorem wtPos_cost (i : Exponent) : cost wtPos i = i z+i w := by
  simp [wtPos, cost, point]

theorem rect_bounds (hm : 0 < m) (hn : 0 < n) (h : Bounds p m n F) :
    Rect p (375*p*m) (375*p*n) F := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [wt₁_cost]
    exact Nat.le_of_mul_le_mul_right
      ((Nat.le_add_right _ _).trans (h i hi).2.2) hn
  · intro i hi
    rw [wt₂_cost]
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [Nat.mul_right_comm (375*p) n m]
    exact (Nat.le_add_left _ _).trans (h i hi).2.2
  · intro i hi
    rw [wtPos_cost]
    obtain ⟨hz,hw,_⟩ := h i hi
    omega

theorem rect_component (hm : 0 < m) (hn : 0 < n) (h : Bounds p m n F) (e : ℕ) :
    Rect p (375*p*m) e (component p e F) := by
  have hr := rect_bounds hm hn (component_bounds h e)
  exact ⟨hr.1, fun _ hi => (component_support hi).2.le, hr.2.2⟩

theorem Rect.invariant (h : Rect p a b F) (i : Exponent) :
    Rect p a b (invariantCoeff p i F) := by
  refine ⟨h.1.invariant p i ?_ ?_, h.2.1.invariant p i ?_ ?_, h.2.2.invariant p i ?_ ?_⟩ <;>
    simp [wt₁, wt₂, wtPos, point]

theorem cap_image {θ η : Point ℕ} (h : Cap θ a F)
    {u : Point (Poly K)} (hu : ∀ s, Cap η (θ s) (u s)) :
    Cap η a (eval₂Hom C u F) := by
  conv_rhs => rw [← support_sum_monomial_coeff F, map_sum]
  apply Cap.sum
  intro i hi
  rw [monomial_eval]
  have hb := (Cap.const η (F.coeff i)).times
    (((hu x).power (i x)).times (((hu y).power (i y)).times
      (((hu z).power (i z)).times ((hu w).power (i w)))))
  rw [Nat.zero_add] at hb
  exact hb.mono (h i hi)

theorem Rect.subst (h : Rect p a b F) : Rect p (a+b) b (rowSubst p F) := by
  have hab : Cap (slotWeight p) (a+b) F := by
    intro i hi
    have hc := Nat.add_le_add (h.1 i hi) (h.2.1 i hi)
    rw [wt₁_cost, wt₂_cost] at hc
    simp only [slotWeight, point, cost, one_mul]
    omega
  have bound (θ : Point ℕ) (s : Slot) : Cap θ (θ s) (X s : Poly K) := Cap.var_bound θ s
  unfold Rect rowSubst
  refine ⟨cap_image hab ?_, cap_image h.2.1 ?_, cap_image h.2.2 ?_⟩
  all_goals
    intro s
    cases s
    · exact bound _ x
    · exact ((bound _ x).times (bound _ y)).mono (by simp [slotWeight, wt₁, wt₂, wtPos, point])
    · exact bound _ z
    · exact ((((bound _ x).power p).times (bound _ w)).mono
        (by simp [slotWeight, wt₁, wt₂, wtPos, point])).plus
        ((((bound _ y).power p).times (bound _ z)).mono
          (by simp [slotWeight, wt₁, wt₂, wtPos, point]))

theorem Rect.direction (h : Rect p a b F) (d : ℕ) :
    Rect p (a+b) b (directional p d F) :=
  (h.invariant (Finsupp.single y d)).subst

theorem cap_strip {θ : Point ℕ} {s : Slot} (h : Cap θ a (X s^d * F)) : Cap θ a F := by
  intro i hi
  have he : i + Finsupp.single s d ∈ (X s^d * F).support := by
    apply mem_support_iff.mpr
    rw [mul_comm, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.mp hi
  apply le_trans _ (h _ he)
  simp only [cost, Finsupp.add_apply, Nat.mul_add]
  omega

theorem Rect.strip {s : Slot} (h : Rect p a b (X s^d * F)) : Rect p a b F :=
  ⟨cap_strip h.1, cap_strip h.2.1, cap_strip h.2.2⟩

/-- A low component yields one bounded quotient for each base increment. -/
theorem low_quotients [Nontrivial K] (hm : 0 < m) (hn : 0 < n)
    (hb : Bounds p m n F) (hd : DirectionalContact p F) (he : e ∈ weightSet p F) :
    ∃ L : ℕ → Poly K, ∀ d < p,
      directional p d (component p e F) = X x^(382*p) * L d ∧
      Rect p (375*p*m+e) e (L d) := by
  classical
  have hex (d : ℕ) : ∃ q : Poly K, d < p →
      directional p d (component p e F) = X x^(382*p) * q ∧ Rect p (375*p*m+e) e q := by
    by_cases h : d < p
    · obtain ⟨q,hq⟩ := hd.component he d h
      have hr := (rect_component hm hn hb e).direction d
      rw [hq] at hr
      exact ⟨q, fun _ => ⟨hq, hr.strip⟩⟩
    · exact ⟨0, fun hy => (h hy).elim⟩
  exact ⟨fun d => (hex d).choose, fun d => (hex d).choose_spec⟩

theorem high_quotient [Nontrivial K] (hm : 0 < m) (hn : 0 < n)
    (hb : Bounds p m n F) (he : 3582*p < e) :
    ∃ q : Poly K, component p e F = X y^(382*p)*q ∧ Rect p (375*p*m) (375*p*n) q := by
  obtain ⟨q,hq⟩ := high_component hb he
  have hr := rect_bounds hm hn (component_bounds hb e)
  rw [hq] at hr
  exact ⟨q,hq,hr.strip⟩

end Singmaster.Graph

