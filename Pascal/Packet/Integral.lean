module

public import Pascal.Packet.Tensor
public import Pascal.Packet.Inverse
public import Mathlib.Data.ZMod.Basic

/-!
# Integral transport and its field reductions

The matrix used over the rationals is the integer numerator. Its entries
have denominator one. Reduction preserves the two inverse identities at
each prime which does not divide the transport denominator.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Matrix

variable {α β σ K : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {d p : ℕ}

/-- The integral numerator in any coefficient ring. -/
def raw (K : Type*) [Ring K] (R : Layer α β d) : Matrix β α K :=
  R.num.map (Int.cast : ℤ → K)

theorem raw_apply [Ring K] (R : Layer α β d) (y : β) (x : α) :
    raw K R y x = (R.num y x : K) := rfl

theorem raw_den (R : Layer α β d) (y : β) (x : α) :
    (raw ℚ R y x).den = 1 := Rat.den_intCast _

theorem raw_num (R : Layer α β d) (y : β) (x : α) :
    (raw ℚ R y x).num = R.num y x := Rat.num_intCast _

theorem raw_product [CommRing K] (R : Layer α β d) :
    raw K R.reverse * raw K R = ((d : K)^2) • (1 : Matrix α α K) := by
  ext x y
  have he := congrArg (fun M : Matrix α α ℤ => (M x y : K)) R.left
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.smul_apply, smul_eq_mul,
    Int.cast_pow, Int.cast_natCast, Matrix.one_apply, apply_ite (Int.cast : ℤ → K),
    Int.cast_one, Int.cast_zero] at he
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  exact he

variable [Field K]

theorem raw_rat (R : Layer α β d) : (raw ℚ R).map (Rat.cast : ℚ → K) = raw K R := by
  ext
  exact Rat.cast_intCast _

/-- Division only occurs in the inverse matrix. -/
noncomputable def rawInv (K : Type*) [Field K] (R : Layer α β d) : Matrix α β K :=
  ((d : K)^2)⁻¹ • raw K R.reverse

theorem raw_left (R : Layer α β d) (hd : (d : K) ≠ 0) :
    rawInv K R * raw K R = 1 := by
  rw [rawInv, Matrix.smul_mul, raw_product, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hd), one_smul]

theorem raw_right (R : Layer α β d) (hd : (d : K) ≠ 0) :
    raw K R * rawInv K R = 1 := by
  have he := raw_product (K := K) R.reverse
  rw [Layer.reverse_reverse] at he
  rw [rawInv, Matrix.mul_smul, he, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hd), one_smul]

theorem denominator_rat (R : Layer α β d) : (d : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr R.positive.ne'

theorem denominator_prime (R : Layer α β d) (hp : d < p) : (d : ZMod p) ≠ 0 :=
  fun he => Nat.not_dvd_of_pos_of_lt R.positive hp ((ZMod.natCast_eq_zero_iff _ _).mp he)

theorem raw_equiv (R : Layer α β d) (hd : (d : K) ≠ 0) :
    Function.Bijective (raw K R).mulVec := by
  have h₁ : Function.LeftInverse (rawInv K R).mulVec (raw K R).mulVec := by
    intro v
    rw [Matrix.mulVec_mulVec, raw_left _ hd, Matrix.one_mulVec]
  have h₂ : Function.RightInverse (rawInv K R).mulVec (raw K R).mulVec := by
    intro v
    rw [Matrix.mulVec_mulVec, raw_right _ hd, Matrix.one_mulVec]
  exact ⟨h₁.injective,h₂.surjective⟩

theorem raw_rat_equiv (R : Layer α β d) : Function.Bijective (raw ℚ R).mulVec :=
  raw_equiv R (denominator_rat R)

theorem raw_prime_equiv [Fact p.Prime] (R : Layer α β d) (hp : d < p) :
    Function.Bijective ((raw ℚ R).map (Rat.cast : ℚ → ZMod p)).mulVec := by
  rw [raw_rat]
  exact raw_equiv R (denominator_prime R hp)

variable [Fintype σ] [DecidableEq σ]

theorem raw_tensor_apply {D : σ → ℕ} (R : ∀ i, Layer α β (D i))
    (y : σ → β) (x : σ → α) :
    raw K (tensorLayer R) y x = ∏ i, ((R i).num (y i) (x i) : K) := by
  rw [raw_apply, tensor_num, Int.cast_prod]

omit [DecidableEq σ] in
theorem tensor_den_ne {D : σ → ℕ} (h : ∀ i : σ, (D i : K) ≠ 0) :
    ((∏ i, D i : ℕ) : K) ≠ 0 := by
  rw [Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => h i

theorem raw_tensor_prime [Fact p.Prime] {D : σ → ℕ} (R : ∀ i, Layer α β (D i))
    (hp : ∀ i, D i < p) :
    Function.Bijective ((raw ℚ (tensorLayer R)).map (Rat.cast : ℚ → ZMod p)).mulVec := by
  rw [raw_rat]
  exact raw_equiv _ (tensor_den_ne (D := D) fun i => denominator_prime (R i) (hp i))

/-- The bank needs no scalar normalizations when the integral
numerators have already been arranged to agree. -/
theorem raw_bank [Fact p.Prime] [CharP K p] {Λ A B : Type*}
    (N a : ℕ) (input : α → A) (output : β → B) (source : A → Mask)
    (target : Λ → σ → B → Mask) (R : Λ → σ → Layer α β d)
    (l : Λ) (y : σ → β) (x : σ → α) :
    let T := packetBank p N a K input output source target (fun j i => (R j i).num)
      (fun _ _ => 1)
    (∏ i, T.transport l i (y i) (x i)) =
      raw K (tensorLayer (d := fun _ => d) (R l)) y x := by
  simp only [packetBank, one_mul, raw_tensor_apply]

theorem raw_bank_rat [Fact p.Prime] [CharP K p] {Λ A B : Type*}
    (N a : ℕ) (input : α → A) (output : β → B) (source : A → Mask)
    (target : Λ → σ → B → Mask) (R : Λ → σ → Layer α β d)
    (l : Λ) (y : σ → β) (x : σ → α) :
    let T := packetBank p N a K input output source target (fun j i => (R j i).num)
      (fun _ _ => 1)
    (∏ i, T.transport l i (y i) (x i)) =
      ((raw ℚ (tensorLayer (d := fun _ => d) (R l)) y x : ℚ) : K) := by
  simpa only [raw_apply, Rat.cast_intCast] using
    (raw_bank (p := p) (K := K) N a input output source target R l y x)

end Singmaster.Packet

