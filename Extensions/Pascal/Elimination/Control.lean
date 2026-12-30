module

public import Pascal.Elimination.First
public import Pascal.Contact.DerivativeBounds

/-!
# Degree and support under differentiation

The first two bounds count powers of the positive slots individually.
The third bound uses the joint weight of the two rows. Vanishing of
a positive partial derivative eliminates that slot below degree p.
-/

@[expose] public section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p m n d e A B : ℕ}
    {a b : Slot} {f g : Poly K} {i : Exponent}

theorem mem_of_pderiv (h : i ∈ (pderiv a f).support) :
    i + Finsupp.single a 1 ∈ f.support ∧ ((i a : K) + 1) ≠ 0 := by
  rw [mem_support_iff, coeff_pderiv] at h
  exact ⟨mem_support_iff.mpr (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

theorem iter_zero_of_cap (a : Slot) (h : ∀ i ∈ f.support, i a < d) :
    (pderiv a)^[d] f = 0 := by
  induction d generalizing f with
  | zero =>
    change f = 0
    exact MvPolynomial.eq_zero_iff.mpr fun i =>
      notMem_support_iff.mp fun hi => Nat.not_lt_zero _ (h i hi)
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    intro i hi
    have h' := h _ (mem_of_pderiv hi).1
    simpa using h'

theorem cap_partial {θ : Point ℕ} (h : Cap θ A f) (a : Slot) :
    Cap θ A (pderiv a f) := by
  intro i hi
  refine le_trans ?_ (h _ (mem_of_pderiv hi).1)
  simp only [cost, Finsupp.add_apply]
  gcongr <;> omega

theorem cap_iter {θ : Point ℕ} (h : Cap θ A f) (a : Slot) (d : ℕ) :
    Cap θ A ((pderiv a)^[d] f) := by
  induction d with
  | zero => exact h
  | succ d ih => rw [Function.iterate_succ_apply']; exact cap_partial ih _

/-- Positive exponents and joint row weight with separate budgets. -/
structure Control (p m n d A : ℕ) (f : Poly K) : Prop where
  first : Cap (point 0 0 1 0) d f
  second : Cap (point 0 0 0 1) d f
  rows : Cap (point n m (n*p) (m*p)) (A*p*m*n) f

namespace Control

theorem of_bounds (h : Bounds p m n f) : Control p m n 3199 375 f := by
  obtain ⟨hz, hw, hrow⟩ := bounds_caps.mp h
  exact ⟨hz, hw, hrow⟩

theorem supports (h : Control p m n d A f) (hi : i ∈ f.support) :
    i z ≤ d ∧ i w ≤ d := by
  simpa [cost, point] using And.intro (h.first i hi) (h.second i hi)

theorem mono (h : Control p m n d A f) (hAB : A ≤ B) : Control p m n d B f :=
  ⟨h.first, h.second, h.rows.mono (by gcongr)⟩

theorem plus (h : Control p m n d A f) (h' : Control p m n d A g) :
    Control p m n d A (f+g) :=
  ⟨h.first.plus h'.first, h.second.plus h'.second, h.rows.plus h'.rows⟩

theorem minus (h : Control p m n d A f) (h' : Control p m n d A g) :
    Control p m n d A (f-g) :=
  ⟨h.first.minus h'.first, h.second.minus h'.second, h.rows.minus h'.rows⟩

theorem times (h : Control p m n d A f) (h' : Control p m n e B g) :
    Control p m n (d+e) (A+B) (f*g) := by
  refine ⟨h.first.times h'.first, h.second.times h'.second, ?_⟩
  simpa only [add_mul] using h.rows.times h'.rows

theorem constant (c : K) : Control p m n 0 A (C c) :=
  ⟨Cap.const _ c, Cap.const _ c, (Cap.const _ c).mono (Nat.zero_le _)⟩

theorem invariant (h : Control p m n d A f) (i : Exponent) :
    Control p m n d A (invariantCoeff p i f) := by
  refine ⟨h.first.invariant p i ?_ ?_, h.second.invariant p i ?_ ?_,
      h.rows.invariant p i le_rfl le_rfl⟩ <;> simp [point]

theorem deriv [Fact p.Prime] (h : Control p m n d A f) (hr : Row a b) :
    Control p m n d A (D p a b f) := by
  rw [← invariant_first hr]
  exact h.invariant _

theorem top (h : Control p m n d A f) (i j : ℕ) : Control p m n d A (part i j f) :=
  ⟨cap_iter (cap_iter h.first w j) z i, cap_iter (cap_iter h.second w j) z i,
    cap_iter (cap_iter h.rows w j) z i⟩

end Control

variable [CharP K p]

theorem no_crossing (hi : i ∈ ((pderiv a)^[d] f).support)
    {j : ℕ} (hj : 0 < j) (hjd : j ≤ d) : ¬ p ∣ i a + j := by
  induction d generalizing i j with
  | zero => omega
  | succ d ih =>
    rw [Function.iterate_succ_apply'] at hi
    obtain ⟨hmem,hne⟩ := mem_of_pderiv hi
    by_cases he : j = 1
    · subst j
      rw [← CharP.cast_eq_zero_iff K p]
      simpa using hne
    have h := ih hmem (j := j-1) (by omega) (by omega)
    rwa [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_assoc,
        show 1+(j-1) = j by omega] at h

theorem iter_prime_zero [Fact p.Prime] (a : Slot) (f : Poly K) :
    (pderiv a)^[p] f = 0 := by
  apply MvPolynomial.eq_zero_iff.mpr
  intro i
  apply notMem_support_iff.mp
  intro hi
  have hp := (Fact.out : p.Prime).pos
  have hlt := Nat.mod_lt (i a) hp
  apply no_crossing (p := p) hi (j := p - i a % p) (by omega) (by omega)
  refine ⟨i a / p + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  have := Nat.mod_add_div (i a) p
  omega

variable [IsDomain K]

theorem slot_dvd (ha : pderiv a f = 0) (hi : i ∈ f.support) : p ∣ i a := by
  have h := coeff_euler a f i
  rw [ha, mul_zero] at h
  have hc : (i a : K) = 0 :=
    (mul_eq_zero.mp (by simpa using h.symm : f.coeff i * (i a : K) = 0)).resolve_left
      (mem_support_iff.mp hi)
  exact (CharP.cast_eq_zero_iff K p _).mp hc

theorem Control.pure (h : Control p m n d A f) (hd : d < p)
    (hz : pderiv z f = 0) (hw : pderiv w f = 0) : Control p m n 0 A f := by
  refine ⟨?_, ?_, h.rows⟩
  · intro i hi
    have he := Nat.eq_zero_of_dvd_of_lt (slot_dvd hz hi) ((h.supports hi).1.trans_lt hd)
    simp [cost, point, he]
  · intro i hi
    have he := Nat.eq_zero_of_dvd_of_lt (slot_dvd hw hi) ((h.supports hi).2.trans_lt hd)
    simp [cost, point, he]

end Singmaster.Contact.Elimination
