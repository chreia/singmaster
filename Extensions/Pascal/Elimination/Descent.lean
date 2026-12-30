module

public import Pascal.Elimination.Basic

/-!
# Descending the two positive exponents

Use the largest pair of positive derivative orders in lexicographic order.
A subtraction at that pair kills it and preserves every preceding zero.
The bound on the number of subtractions depends only on the original
positive degrees.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p : ℕ} {a b : Slot} {f u : Poly K}

/-- Base and positive slots belonging to the same row. -/
def Row (a b : Slot) : Prop := (a = x ∧ b = z) ∨ (a = y ∧ b = w)

theorem Row.base_ne (h : Row a b) : a ≠ z ∧ a ≠ w := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

def part (i j : ℕ) (f : Poly K) : Poly K :=
  (pderiv z)^[i] ((pderiv w)^[j] f)

theorem part_z (i j : ℕ) (f : Poly K) :
    part (i+1) j f = pderiv z (part i j f) :=
  Function.iterate_succ_apply' _ _ _

theorem part_w (i j : ℕ) (f : Poly K) :
    part i (j+1) f = pderiv w (part i j f) := by
  unfold part
  rw [Function.iterate_succ_apply']
  exact ((commute_pderiv z w).iterate_left i).eq _

theorem part_zero (i j : ℕ) : part i j (0 : Poly K) = 0 := by
  unfold part
  rw [Function.iterate_fixed (map_zero (pderiv w)), Function.iterate_fixed (map_zero (pderiv z))]

theorem part_step (hr : Row a b) (hz : pderiv z u = 0) (hw : pderiv w u = 0)
    (i j : ℕ) (f : Poly K) :
    part i j (step p a b u f) = step p a b u (part i j f) := by
  have h₁ : Function.Commute (pderiv z) (step p a b u) := step_comm p b hr.base_ne.1 hz
  have h₂ : Function.Commute (pderiv w) (step p a b u) := step_comm p b hr.base_ne.2 hw
  unfold part
  rw [(h₂.iterate_left j).eq, (h₁.iterate_left i).eq]

variable [IsDomain K] [Fact p.Prime] [CharP K p]

private theorem usable_row {i j : ℕ} (pos : 0 < i ∨ 0 < j)
    (hu : part i j f ≠ 0) (hz : pderiv z (part i j f) = 0)
    (hw : pderiv w (part i j f) = 0) :
    ∃ a b, Row a b ∧ step p a b (part i j f) f ≠ 0 := by
  set u := part i j f with he
  rcases pos with hi | hj
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hr : Row x z := Or.inl ⟨rfl,rfl⟩
    refine ⟨x,z,hr,fun h => ?_⟩
    have he' : pderiv z (part l j f) = u := (part_z l j f).symm.trans he.symm
    exact step_ne_zero (p := p) x hu hz he'
      (by rw [← part_step hr hz hw, h, part_zero])
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hr : Row y w := Or.inr ⟨rfl,rfl⟩
    refine ⟨y,w,hr,fun h => ?_⟩
    have he' : pderiv w (part i l f) = u := (part_w i l f).symm.trans he.symm
    exact step_ne_zero (p := p) y hu hw he'
      (by rw [← part_step hr hz hw, h, part_zero])

/-- Any property of f carried through a leading-coefficient subtraction
is carried through elimination in at most B² subtractions. -/
theorem descend {B : ℕ} (hB : 0 < B) (P : ℕ → Poly K → Prop)
    (carry : ∀ {s : ℕ} {a b : Slot} {f : Poly K} {i j : ℕ},
      Row a b → P s f → pderiv z (part i j f) = 0 → pderiv w (part i j f) = 0 →
      P (s+1) (step p a b (part i j f) f))
    (hf : f ≠ 0) (h₀ : P 0 f)
    (hz : (pderiv z)^[B] f = 0) (hw : (pderiv w)^[B] f = 0) :
    ∃ s ≤ B*B, ∃ g, g ≠ 0 ∧ P s g ∧ pderiv z g = 0 ∧ pderiv w g = 0 := by
  have vanish (g : Poly K) (hw' : (pderiv w)^[B] g = 0) (i j : ℕ)
      (hj : B ≤ j) : part i j g = 0 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    unfold part
    rw [Nat.add_comm B, Function.iterate_add_apply, hw',
        Function.iterate_fixed (map_zero (pderiv w)), Function.iterate_fixed (map_zero (pderiv z))]
  suffices main : ∀ r s : ℕ, ∀ g : Poly K, g ≠ 0 → P s g → (pderiv w)^[B] g = 0 →
      (∀ i j : ℕ, r < i*B+j → part i j g = 0) →
      ∃ t ≤ s+r, ∃ v, v ≠ 0 ∧ P t v ∧ pderiv z v = 0 ∧ pderiv w v = 0 by
    rw [← Nat.zero_add (B*B)]
    apply main _ _ f hf h₀ hw
    intro i j h
    by_cases hj : B ≤ j
    · exact vanish f hw i j hj
    have hi : B ≤ i := by
      by_contra! lt
      have le := Nat.mul_le_mul_right B (show i+1 ≤ B from lt)
      rw [Nat.succ_mul] at le
      omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hi
    unfold part
    rw [((commute_pderiv z w).iterate_iterate (B+l) j).eq, Nat.add_comm B,
        Function.iterate_add_apply, hz, Function.iterate_fixed (map_zero (pderiv z)),
        Function.iterate_fixed (map_zero (pderiv w))]
  intro r
  induction r with
  | zero =>
    intro s g hg hP _ high
    refine ⟨s, le_rfl, g, hg, hP, ?_, ?_⟩
    · simpa [part] using high 1 0 (by simpa using hB)
    · simpa [part] using high 0 1 (by simp)
  | succ r ih =>
    intro s g hg hP hw' high
    by_cases low : ∀ i j : ℕ, r < i*B+j → part i j g = 0
    · obtain ⟨t,ht,vs⟩ := ih s g hg hP hw' low
      exact ⟨t, by omega, vs⟩
    push Not at low
    obtain ⟨i,j,hij,hu⟩ := low
    have hm : i*B+j = r+1 := Nat.le_antisymm (le_of_not_gt fun hh => hu (high i j hh)) hij
    have hj : j < B := lt_of_not_ge fun h => hu (vanish g hw' i j h)
    have hzu : pderiv z (part i j g) = 0 := by
      rw [← part_z]
      apply high
      rw [Nat.succ_mul]
      omega
    have hwu : pderiv w (part i j g) = 0 := by rw [← part_w]; exact high _ _ (by omega)
    have pos : 0 < i ∨ 0 < j := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn.1, Nat.eq_zero_of_le_zero hn.2] at hij
    obtain ⟨a,b,hr,hg'⟩ := usable_row (p := p) pos hu hzu hwu
    rw [show s + r.succ = (s+1)+r by omega]
    refine ih _ _ hg' (carry hr hP hzu hwu) ?_ ?_
    · change part 0 B _ = 0
      rw [part_step hr hzu hwu, vanish g hw' 0 B le_rfl, step_zero]
    intro i' j' h
    rw [part_step hr hzu hwu]
    by_cases higher : r+1 < i'*B+j'
    · rw [high i' j' higher, step_zero]
    by_cases large : B ≤ j'
    · rw [vanish g hw' i' j' large, step_zero]
    have eq : i' = i := by
      rcases lt_trichotomy i' i with lt | eq | gt
      · have := Nat.mul_le_mul_right B (show i'+1 ≤ i from lt)
        rw [Nat.succ_mul] at this
        omega
      · exact eq
      · have := Nat.mul_le_mul_right B (show i+1 ≤ i' from gt)
        rw [Nat.succ_mul] at this
        omega
    subst i'
    obtain rfl : j' = j := by omega
    exact step_self _ _ _ _

end Singmaster.Contact.Elimination

end
