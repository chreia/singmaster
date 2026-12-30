module

public import Pascal.Contact.Derivative

/-!
# Support bounds for all invariant derivatives

View the expansion at the variable center as a polynomial in the increment
with coefficients in the center variables. Taking an increment coefficient
preserves every weight compatible with the two-slot carry.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {p m n h₁ h₂ : ℕ} {K : Type*} [CommRing K]

def CoeffCap (θ : Point ℕ) (d : ℕ) (F : Poly (Poly K)) : Prop :=
  ∀ i, Cap θ d (F.coeff i)

namespace CoeffCap

variable {θ : Point ℕ} {a b : ℕ} {F G : Poly (Poly K)}

theorem mono (hF : CoeffCap θ a F) (h : a ≤ b) : CoeffCap θ b F :=
  fun i => (hF i).mono h

private theorem cap_zero : Cap θ a (0 : Poly K) := by
  intro i hi
  simp at hi

theorem const {f : Poly K} (hf : Cap θ a f) : CoeffCap θ a (C f) := by
  intro i
  rw [coeff_C]
  split
  · exact hf
  · exact cap_zero

theorem var_bound (θ : Point ℕ) (s : Slot) : CoeffCap θ 0 (X s : Poly (Poly K)) := by
  intro i
  rw [coeff_X]
  split
  · simpa using Cap.const θ (1 : K)
  · exact cap_zero

theorem plus (hF : CoeffCap θ a F) (hG : CoeffCap θ a G) : CoeffCap θ a (F+G) := by
  intro i
  simpa using (hF i).plus (hG i)

theorem neg (hF : CoeffCap θ a F) : CoeffCap θ a (-F) := by
  intro i
  rw [coeff_neg]
  exact (hF i).neg

theorem sum {I : Type*} {s : Finset I} {H : I → Poly (Poly K)}
    (h : ∀ i ∈ s, CoeffCap θ a (H i)) : CoeffCap θ a (∑ i ∈ s, H i) := by
  intro j
  rw [coeff_sum]
  exact Cap.sum (fun i hi => h i hi j)

theorem times (hF : CoeffCap θ a F) (hG : CoeffCap θ b G) :
    CoeffCap θ (a+b) (F*G) := by
  intro i
  rw [coeff_mul]
  exact Cap.sum (fun j _ => (hF j.1).times (hG j.2))

theorem power (hF : CoeffCap θ a F) (r : ℕ) : CoeffCap θ (a*r) (F^r) := by
  induction r with
  | zero => simpa using const (Cap.const θ (1 : K))
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.times hF

theorem carry_bound (p : ℕ) (θ : Point ℕ) (s : Slot) :
    CoeffCap θ (θ s*p) (carry p (C (X s)) (X s) : Poly (Poly K)) := by
  unfold carry
  apply CoeffCap.neg
  apply CoeffCap.sum
  intro i hi
  have hip : i ≤ p := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  have h := (((const (Cap.var_bound (K := K) θ s)).power i).times
    ((var_bound (K := K) θ s).power (p-i))).times
    (const (Cap.const θ ((p.choose i / p : ℕ) : K)))
  rw [map_natCast, map_natCast, Nat.zero_mul, Nat.add_zero] at h
  exact h.mono (Nat.mul_le_mul_left _ hip)

theorem expand {f : Poly K} (hf : Cap θ a f) (p : ℕ)
    (hz : θ x*p ≤ θ z) (hw : θ y*p ≤ θ w) : CoeffCap θ a (expandAt p C X f) := by
  have hs (s : Slot) : CoeffCap θ (θ s) (C (X s) + X s : Poly (Poly K)) :=
    (const (Cap.var_bound θ s)).plus ((var_bound θ s).mono (Nat.zero_le _))
  let t : Point (Poly (Poly K)) := add p (C ∘ X) X
  have ht (s : Slot) : CoeffCap θ (θ s) (t s) := by
    cases s with
    | x => exact hs x
    | y => exact hs y
    | z => exact (hs z).plus ((carry_bound p θ x).mono hz)
    | w => exact (hs w).plus ((carry_bound p θ y).mono hw)
  conv_rhs => rw [← support_sum_monomial_coeff f, map_sum]
  apply CoeffCap.sum
  intro i hi
  rw [expandAt, monomial_eval]
  have h := (const (Cap.const θ (f.coeff i))).times
    (((ht x).power (i x)).times (((ht y).power (i y)).times
      (((ht z).power (i z)).times ((ht w).power (i w)))))
  rw [Nat.zero_add] at h
  exact h.mono (hf i hi)

end CoeffCap

theorem Cap.invariant {θ : Point ℕ} {a : ℕ} {f : Poly K} (hf : Cap θ a f)
    (p : ℕ) (i : Exponent) (hz : θ x*p ≤ θ z) (hw : θ y*p ≤ θ w) :
    Cap θ a (invariantCoeff p i f) :=
  CoeffCap.expand hf p hz hw i

theorem Bounds.invariant {f : Poly K} (hf : Bounds p m n f) (i : Exponent) :
    Bounds p m n (invariantCoeff p i f) := by
  obtain ⟨hz,hw,h⟩ := bounds_caps.mp hf
  refine bounds_caps.mpr ⟨hz.invariant p i ?_ ?_, hw.invariant p i ?_ ?_,
    h.invariant p i le_rfl le_rfl⟩ <;> simp [point]

end Singmaster.Contact

