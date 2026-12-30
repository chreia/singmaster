module

public import Pascal.Numeric.Chosen
public import Pascal.Taylor.Main
public import Pascal.Numeric.Vaughan
public import Pascal.Numeric.Fourier
public import Pascal.Numeric.Carry
public import Pascal.Numeric.Interior
public import Mathlib.Tactic.FinCases

/-!
# An explicit interior theorem for repeated binomial coefficients
-/

@[expose] public section

namespace Singmaster.Numeric

theorem intCancel {T : ℕ} {P : ℝ} (s : Scale T P) : IntCancel T P :=
  Taylor.cancel s.large s.pos s.huge

theorem cancellation {T : ℕ} {P : ℝ} (s : Scale T P) : PrimeCancel T P :=
  primeCancel s (lambdaCancel s (intCancel s))

/-- A gap estimate only needs the power bound on the larger row. -/
theorem power_gap_poly {C t N M n m : ℕ} (hc : 0 < C)
    (h₁ : Left t N M) (h₂ : Left t n m)
    (hx : 2^((1000000*C)^21) ≤ M) (hm : M < m) (hN : N ≤ M^C) :
    (N-n+(m-M))^50 < M := by
  have hn := Carry.row_le h₁ h₂ hm
  have hnm := h₂.2
  have hu : ∀ i, M ≤ entries N M n m i := by
    intro i
    fin_cases i <;> simp [entries] <;> omega
  have hv : ∀ i, entries N M n m i ≤ M^C := by
    intro i
    fin_cases i <;> simp [entries] <;> omega
  obtain ⟨P,s,w⟩ := window_exists_poly hc hx hu hv
  exact gap_of_window h₁ h₂ hm w s (cancellation s) (fourier s (weight_pos s))

/-- A single exponential in the row exponent suffices for the pair gap. -/
theorem interior_pair_gap_poly {C t : ℕ} (hc : 0 < C) :
    Nearby.PairGap t C (2^((1000000*C)^21)) := by
  have he : 4 ≤ (1000000*C)^21 :=
    (show 4 ≤ 1000000*C by omega).trans (Nat.le_self_pow (by decide) _)
  have hx : 9 ≤ (2:ℕ)^((1000000*C)^21) :=
    (show 9 ≤ (2:ℕ)^4 by decide).trans (Nat.pow_le_pow_right (by decide) he)
  exact fun {n m N M} h₁ h₂ =>
    Nearby.pairGap_of_power (t := t) (C := C) (fun u v hm hu hn _ =>
      power_gap_poly hc u v hm hu hn) hx h₁ h₂

theorem finite_interior_poly {C : ℕ} (hc : 0 < C) (t : ℕ) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^C).card ≤ 2^((1000000*C)^21)+2 :=
  Nearby.interior (interior_pair_gap_poly hc)

theorem power_gap {C t N M n m : ℕ} (hc : 0 < C)
    (h₁ : Left t N M) (h₂ : Left t n m)
    (hx : 2^(2^(5000000*C)) ≤ M) (hm : M < m) (hN : N ≤ M^C) :
    (N-n+(m-M))^50 < M :=
  power_gap_poly hc h₁ h₂ ((polynomial_cutoff_le hc).trans hx) hm hN

theorem power_gap_left {C t N M n m : ℕ} (hc : 0 < C)
    (h₁ : Left t N M) (h₂ : Left t n m)
    (hx : 2^(2^(5000000*C)) ≤ M) (hm : M < m) (hN : N ≤ M^C) (_ : n ≤ m^C) :
    (N-n+(m-M))^50 < M :=
  power_gap hc h₁ h₂ hx hm hN

theorem finite_interior {C : ℕ} (hc : 0 < C) (t : ℕ) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^C).card ≤ 2^(2^(5000000*C))+2 :=
  interior_card_le (t:=t) power_gap_left hc

theorem two_interior (C t : ℕ) (ht : 2^((2^(2^(5000000*(C+1))))^(C+1)) ≤ t) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^C).card ≤ 2 :=
  interior_two power_gap_left C ht

theorem interior : InteriorBound :=
  interior_bound power_gap_left

end Singmaster.Numeric

#print axioms Singmaster.Numeric.power_gap
#print axioms Singmaster.Numeric.finite_interior
#print axioms Singmaster.Numeric.two_interior
#print axioms Singmaster.Numeric.interior
