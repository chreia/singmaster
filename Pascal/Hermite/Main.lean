module

public import Pascal.Hermite.Height

/-!
# Rational elementary Hermite transport

The rational matrix is defined before choosing any characteristic.
All entries at all integer shifts use the same denominator. The
cleared numerator acts on samples by the same formula in every
characteristic in which the nodes are distinct.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Hermite

open Polynomial

variable {m ν : ℕ}

/-- Rational matrix acting on ordinary Taylor data. -/
def rational (m ν : ℕ) (t : ℤ) : Matrix (Index m ν) (Index m ν) ℚ :=
  Matrix.of fun j i => (num m ν t j i : ℚ) / (den m ν : ℚ)

theorem rational_clear (t : ℤ) (j i : Index m ν) :
    (den m ν : ℚ) * rational m ν t j i = (num m ν t j i : ℚ) := by
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (den_pos m ν).ne')

theorem rational_sample {f : ℚ[X]} (hf : f.natDegree < m*ν) (t : ℤ) (j : Index m ν) :
    ∑ i : Index m ν, rational m ν t j i * sample 0 i f = sample (t : ℚ) j f := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr (den_pos m ν).ne')
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, rational_clear]
  exact transport_sample (fun _ _ _ _ h => Nat.cast_injective h) hf _ _

theorem rational_mul (m ν : ℕ) (s t : ℤ) :
    rational m ν s * rational m ν t = rational m ν (s+t) := by
  ext j i
  rw [Matrix.mul_apply]
  have he := congrArg (fun A : Matrix (Index m ν) (Index m ν) ℤ => (A j i : ℚ))
    (num_mul m ν s t)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero (R := ℚ) |>.mpr (den_pos m ν).ne'))
  rw [sq, Finset.mul_sum, mul_assoc, rational_clear]
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro k _
  rw [mul_mul_mul_comm, rational_clear, rational_clear]

@[simp] theorem rational_zero (m ν : ℕ) : rational m ν 0 = 1 := by
  ext j i
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr (den_pos m ν).ne')
  rw [rational_clear, num_zero, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  simp [Matrix.one_apply]

theorem rational_neg_mul (m ν : ℕ) (t : ℤ) :
    rational m ν (-t) * rational m ν t = 1 := by
  rw [rational_mul, neg_add_cancel, rational_zero]

theorem rational_mul_neg (m ν : ℕ) (t : ℤ) :
    rational m ν t * rational m ν (-t) = 1 := by
  rw [rational_mul, add_neg_cancel, rational_zero]

end Singmaster.Hermite
