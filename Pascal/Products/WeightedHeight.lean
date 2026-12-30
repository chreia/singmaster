module

public import Pascal.Products.Positive
public import Pascal.Products.Weight

/-!
# Entry bounds at a common integer scale

Raising each coordinate size to the same power clears all denominators
of the weight comparison. Both matrix blocks use this comparison directly.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial

variable {A B : Type*} {t M N J k e S d a H : ℕ} {θ : Fin 4 → ℕ}
  {z : Fin 4 → ℕ} {s : Exp4}

/-- A common upper bound after raising coordinate sizes to an integer power. -/
def CoordinateBound (θ : Fin 4 → ℕ) (S H : ℕ) (z : Fin 4 → ℕ) : Prop :=
  ∀ j, (z j + 1)^S ≤ H^(θ j)

theorem coordinateBound_four
    (h₀ : (z 0 + 1)^(M*a) ≤ H) (h₁ : (z 1 + 1)^(N*a) ≤ H)
    (h₂ : (z 2 + 1)^(e*a) ≤ H) (h₃ : (z 3 + 1)^(e*a) ≤ H) :
    CoordinateBound (weights4 M N e) (scale4 M N e * a) H z := by
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · rw [show scale4 M N e * a = M*a * (N*e) by unfold scale4; ac_rfl, pow_mul]
    exact Nat.pow_le_pow_left h₀ _
  · rw [show scale4 M N e * a = N*a * (M*e) by unfold scale4; ac_rfl, pow_mul]
    exact Nat.pow_le_pow_left h₁ _
  · rw [show scale4 M N e * a = e*a * (M*N) by unfold scale4; ac_rfl, pow_mul]
    exact Nat.pow_le_pow_left h₂ _
  · rw [show scale4 M N e * a = e*a * (M*N) by unfold scale4; ac_rfl, pow_mul]
    exact Nat.pow_le_pow_left h₃ _

namespace CoordinateBound

theorem monomial_le (h : CoordinateBound θ S H z) (hH : 0 < H)
    (hs : WeightedRow θ d s) :
    (∏ j, (z j + 1)^(s j)) ^ S ≤ H^d := by
  rw [WeightedRow, Finsupp.sum_fintype _ _ (by simp)] at hs
  apply le_trans _ (Nat.pow_le_pow_right hH hs)
  rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro j _
  rw [pow_right_comm, pow_mul]
  exact Nat.pow_le_pow_left (h j) _

theorem coeff_le (h : CoordinateBound θ S H z) (hH : 0 < H)
    (hs : WeightedRow θ d s) (i : Exp4) :
    ((shift (fun j => (z j : ℤ)) (monomial s 1)).coeff i).natAbs ^ S ≤ H^d := by
  apply (Nat.pow_le_pow_left (coeff_le_totalMass _ _) _).trans
  rw [totalMass_shift_monomial]
  exact h.monomial_le hH hs

theorem block_le (h : CoordinateBound θ S H z) (hH : 0 < H)
    (hs : WeightedRow θ d s) (hz : M ≤ z 0) (k : ℕ) (i : Exp4) :
    ((shift (fun j => (z j : ℤ)) (P M (X 0)^k * monomial s 1)).coeff i).natAbs ^ S ≤
      H^(θ 0 * M * k + d) := by
  apply (Nat.pow_le_pow_left (coeff_shift_block_le z 0 hz k s i) S).trans
  rw [Nat.mul_pow, pow_add, pow_right_comm, Nat.mul_assoc, pow_mul H]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (h 0) _) (h.monomial_le hH hs)

end CoordinateBound

namespace Center

variable {r₁ r₂ : Exp4 → Prop} (c : A → Center t M) (f : B → Center t N)
    (i : (A × B) × Jet J) (hH : 0 < H)
    (hz : CoordinateBound θ S H ((grid ℕ c f).point i.1))

theorem grid_point_int :
    (grid ℤ c f).point i.1 = (fun j => ((grid ℕ c f).point i.1 j : ℤ)) :=
  funext (grid_intCast c f i.1)

include hH hz in
theorem columns_le (p : Subtype r₁) (hp : WeightedRow θ d p.1) :
    ((grid ℤ c f).columns J 1 r₁ i p).natAbs ^ S ≤ H^d := by
  rw [Grid.columns, grid_point_int c f i, one_mul]
  exact hz.coeff_le hH hp i.2.1

include hH hz in
theorem S₁_le (hS : 0 < S) (p : Subtype (WeightedRow θ d) ⊕ Subtype r₂) :
    ((grid ℤ c f).S₁ J (WeightedRow θ d) r₂ i p).natAbs ^ S ≤ H^d := by
  cases p with
  | inl p => exact columns_le c f i hH hz p p.2
  | inr p =>
    change (0 : ℤ).natAbs ^ S ≤ _
    rw [Int.natAbs_zero, zero_pow hS.ne']
    exact Nat.zero_le _

include hH hz in
theorem S₂_le (hS : 0 < S) (p : Subtype r₁ ⊕ Subtype (WeightedRow θ d)) :
    ((grid ℤ c f).S₂ M k J r₁ (WeightedRow θ d) i p).natAbs ^ S ≤
      H^(θ 0 * M * k + d) := by
  cases p with
  | inl p =>
    change (0 : ℤ).natAbs ^ S ≤ _
    rw [Int.natAbs_zero, zero_pow hS.ne']
    exact Nat.zero_le _
  | inr p =>
    change ((grid ℤ c f).columns J (P M (X 0)^k) (WeightedRow θ d) i p).natAbs ^ S ≤ _
    rw [Grid.columns, grid_point_int c f i]
    exact hz.block_le hH p.2 (c i.1.1).le_x k i.2.1

end Center

end Singmaster.Products
