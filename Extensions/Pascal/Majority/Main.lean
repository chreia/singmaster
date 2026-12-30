module

public import Pascal.Majority.Weight
public import Pascal.Majority.Budget

/-!
# Repeated low and high representatives

Multiply the repeated expressions by an ordinary selector. The exact quotient,
degree bounds and evaluations hold simultaneously for this pair.
-/

@[expose] public section

namespace Singmaster.Majority

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The low probe row, including its ordinary selector. -/
def first (U : Finset ι) (k : ℕ) (A B : ι → R) (P : R) : R := P * low U k A B

/-- The high probe row with the common divisor already removed. -/
noncomputable def second (U : Finset ι) (k : ℕ) (B C : ι → R) (P : R) : R :=
  P * quotient U k B C

variable {U bad : Finset ι} {A B C : ι → R} {P Q : R} {k t J c D : ℕ}

section Evaluation

variable (hdiv : ∀ i ∈ U, B i = Q ^ (D * t - 2 * J) * C i)

include hdiv

theorem second_identity (k : ℕ) (P : R) :
    Q ^ exponent U.card k t J D * second U k B C P = P * high U k B := by
  rw [second, mul_left_comm, high_eq_pow_mul_quotient k hdiv, exponent]

variable {T : Type*} [CommRing T] (φ : R →+* T)

/-- The low evaluation agrees with the high evaluation on any helper, even
when all variables in the exceptional blocks are left unrestricted. -/
theorem helper (hk : bad.card ≤ k) (h : ∀ i ∈ U, i ∉ bad → φ (A i) = φ (B i)) :
    φ (first U k A B P) = φ (Q ^ exponent U.card k t J D * second U k B C P) := by
  rw [first, second_identity hdiv, map_mul, map_mul, map_low_eq_high φ hk h]

/-- On the selected label both evaluations recover the ordinary selector. -/
theorem target (hk : bad.card ≤ k)
    (h : ∀ i ∈ U, i ∉ bad → φ (A i) = φ (B i))
    (h₁ : ∀ i ∈ U, i ∉ bad → φ (B i) = 1) :
    φ (first U k A B P) = φ P ∧
    φ (Q ^ exponent U.card k t J D * second U k B C P) = φ P := by
  rw [helper hdiv φ hk h, second_identity hdiv, map_mul, map_high_eq_one φ hk h₁, mul_one]
  exact ⟨rfl, rfl⟩

/-- Other targets are killed by the selector alone. -/
theorem other (A : ι → R) (k : ℕ) (h : φ P = 0) :
    φ (first U k A B P) = 0 ∧
    φ (Q ^ exponent U.card k t J D * second U k B C P) = 0 := by
  rw [first, second_identity hdiv, map_mul, map_mul, h, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

end Evaluation

/-- The ordinary cutoff for the first block in units of `scale`. -/
def firstCut (N t D scale : ℕ) : ℕ := (2 * D - 1) * (N * t) * scale / 2

theorem ordinary (F : Filtration R) {scale : ℕ}
    (b : Budget U.card k t J c D)
    (hP : F.bound (3 * (J + 1) * scale) P)
    (hA : ∀ i ∈ U, F.bound (lowCost t J c D * scale) (A i))
    (hB : ∀ i ∈ U, F.bound (c * t * scale) (B i))
    (hC : ∀ i ∈ U, F.bound (c * t * scale) (C i)) :
    F.bound (firstCut U.card t D scale) (first U k A B P) ∧
    F.bound ((c + 2) * (U.card * t) * scale) (second U k B C P) := by
  constructor
  · refine F.mono (F.times hP (F.low_uniform k hA hB)) ?_
    rw [firstCut, Nat.le_div_iff_mul_le (show 0 < 2 by decide)]
    have h := Nat.mul_le_mul_right scale b.low
    have hs := Nat.mul_le_mul_left k
      (Nat.sub_le (c * t * scale) (lowCost t J c D * scale))
    have hD := Nat.sub_add_cancel (show 1 ≤ 2 * D by have := b.divisor; omega)
    have he := congrArg (fun x => x * (U.card * t) * scale) hD
    linarith only [h, hs, he]
  · refine F.mono (F.times hP (F.quotient_uniform k hB hC)) ?_
    have h := Nat.mul_le_mul_right scale b.high
    simpa only [Nat.add_mul, Nat.mul_assoc] using h

/-- The cost in a fixed channel never grows with the number of blocks. -/
theorem channel (F : Filtration R) (j : ι) (k : ℕ) {d : ℕ}
    (hP : F.bound 0 P)
    (hA : ∀ i ∈ U, F.bound (if i = j then d else 0) (A i))
    (hB : ∀ i ∈ U, F.bound (if i = j then d else 0) (B i))
    (hC : ∀ i ∈ U, F.bound (if i = j then d else 0) (C i)) :
    F.bound d (first U k A B P) ∧ F.bound d (second U k B C P) := by
  have h₁ := (F.one_block j k hA hB).1
  have h₂ := F.quotient_one_block j k hB hC
  simpa only [first, second, Nat.zero_add] using And.intro (F.times hP h₁) (F.times hP h₂)

end Singmaster.Majority
