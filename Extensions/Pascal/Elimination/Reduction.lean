module

public import Pascal.Elimination.Combination

/-!
# Elimination in four variables

A subtraction doubles the row budget and increases the order by at most one.
The leading coefficient has no positive variables, so the positive degrees
never grow. At the end take ordinary base derivatives until both vanish.
-/

@[expose] public section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] [IsDomain K] {p m n A B r d : ℕ}
    {a b : Slot} {f g : Poly K} [Fact p.Prime] [CharP K p]

/-- A row budget uniform in the prime and in the row lengths. -/
def budget (A B : ℕ) : ℕ := A * 2^(B*B)

theorem positive_elimination (hd : d < p) (hf : f ≠ 0) (h : Control p m n d A f) :
    ∃ g, g ≠ 0 ∧ Control p m n 0 (budget A (d+1)) g ∧
      Combination p m n (budget A (d+1)) ((d+1)*(d+1)) f g ∧
      pderiv z g = 0 ∧ pderiv w g = 0 := by
  let P (s : ℕ) (g : Poly K) := Control p m n d (A*2^s) g ∧
    Combination p m n (A*2^s) s f g
  have h₀ : P 0 f := by
    simp only [P, pow_zero, mul_one]
    exact ⟨h, Combination.self _ _ _ _ _ _⟩
  have carry : ∀ {s : ℕ} {a b : Slot} {g : Poly K} {i j : ℕ},
      Row a b → P s g → pderiv z (part i j g) = 0 → pderiv w (part i j g) = 0 →
      P (s+1) (step p a b (part i j g) g) := by
    intro s a b g i j hr hg hz hw
    obtain ⟨hsize,hcomb⟩ := hg
    have hu := (hsize.top i j).pure hd hz hw
    have hu' := hu.deriv hr
    have he : A*2^(s+1) = A*2^s + A*2^s := by rw [pow_succ, ← mul_assoc, mul_two]
    simp only [P, step, he]
    constructor
    · simpa only [Nat.zero_add] using
        (hu.times (hsize.deriv hr)).minus (hu'.times hsize)
    · exact ((hcomb.deriv hr).times hu).minus
        ((hcomb.times hu').mono le_rfl (Nat.le_succ _))
  have hz := iter_zero_of_cap (f := f) (d := d+1) z (fun i hi => Nat.lt_succ_of_le (h.supports hi).1)
  have hw := iter_zero_of_cap (f := f) (d := d+1) w (fun i hi => Nat.lt_succ_of_le (h.supports hi).2)
  obtain ⟨s,hs,g,hg,⟨hg₁,hg₂⟩,hz',hw'⟩ := descend (Nat.succ_pos d) P carry hf h₀ hz hw
  have le : A*2^s ≤ budget A (d+1) :=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by decide) hs)
  exact ⟨g,hg,((hg₁.pure hd hz' hw').mono le),hg₂.mono le hs,hz',hw'⟩

omit [IsDomain K] in
private theorem last (a : Slot) (hf : f ≠ 0) (hd : (pderiv a)^[d] f = 0) :
    ∃ i < d, (pderiv a)^[i] f ≠ 0 ∧ pderiv a ((pderiv a)^[i] f) = 0 := by
  induction d with
  | zero => exact (hf hd).elim
  | succ d ih =>
    by_cases h : (pderiv a)^[d] f = 0
    · obtain ⟨i,hi,hu⟩ := ih h
      exact ⟨i, by omega, hu⟩
    · exact ⟨d,Nat.lt_succ_self _,h,by rwa [Function.iterate_succ_apply'] at hd⟩

omit [IsDomain K] in
private theorem preserve_killed (a : Slot) (i : ℕ) (t : Slot) (ht : pderiv t g = 0) :
    pderiv t ((pderiv a)^[i] g) = 0 := by
  rw [((commute_pderiv t a).iterate_right i).eq, ht, Function.iterate_fixed (map_zero (pderiv a))]

omit [IsDomain K] in
theorem finish_row (hr : Row a b) (hg : g ≠ 0) (hb : pderiv b g = 0)
    (h : Control p m n 0 A g) (hc : Combination p m n A r f g) :
    ∃ v, v ≠ 0 ∧ Control p m n 0 A v ∧ Combination p m n A (r+p) f v ∧
      pderiv a v = 0 ∧ ∀ t, pderiv t g = 0 → pderiv t v = 0 := by
  obtain ⟨i,hi,hnz,hzero⟩ := last a hg (iter_prime_zero (p := p) a g)
  have full (j : ℕ) : Control p m n 0 A ((pderiv a)^[j] g) ∧
      Combination p m n A (r+j) f ((pderiv a)^[j] g) := by
    induction j with
    | zero => exact ⟨h,hc⟩
    | succ j ih =>
      have he : D p a b ((pderiv a)^[j] g) = (pderiv a)^[j+1] g := by
        rw [Function.iterate_succ_apply', D, preserve_killed a j b hb, mul_zero, sub_zero]
      rw [← he, ← Nat.add_assoc]
      exact ⟨ih.1.deriv hr, ih.2.deriv hr⟩
  exact ⟨_, hnz, (full i).1, (full i).2.mono le_rfl (by omega), hzero, preserve_killed a i⟩

/-- Simultaneously remove the positive slots and reduce the base
exponents to multiples of the characteristic. -/
theorem reduce (hp : (d+1)*(d+1) ≤ p) (hf : f ≠ 0) (h : Control p m n d A f) :
    ∃ v, v ≠ 0 ∧ Control p m n 0 (budget A (d+1)) v ∧
      Combination p m n (budget A (d+1)) (3*p) f v ∧ ∀ t, pderiv t v = 0 := by
  have hd : d < p := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)) hp
  obtain ⟨g,hg,hg₁,hg₂,hz,hw⟩ := positive_elimination hd hf h
  obtain ⟨u,hu,hu₁,hu₂,hx,keep⟩ :=
    finish_row (a := x) (b := z) (Or.inl ⟨rfl,rfl⟩) hg hz hg₁ hg₂
  obtain ⟨v,hv,hv₁,hv₂,hy,keep'⟩ :=
    finish_row (a := y) (b := w) (Or.inr ⟨rfl,rfl⟩) hu (keep w hw) hu₁ hu₂
  refine ⟨v,hv,hv₁,hv₂.mono le_rfl (by omega),?_⟩
  intro t
  cases t with
  | x => exact keep' x hx
  | y => exact hy
  | z => exact keep' z (keep z hz)
  | w => exact keep' w (keep w hw)

end Singmaster.Contact.Elimination
