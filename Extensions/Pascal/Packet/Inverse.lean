module

public import Pascal.Packet.Bank

/-!
# Inverting the normalized transport

The same edge numerators work over any field in which the common
denominator survives. Tensoring across channels preserves both inverse
identities.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Matrix

variable {α β σ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {d : ℕ}

/-- A transport numerator divided by its common denominator. -/
noncomputable def normalized (K : Type*) [Field K] (R : Layer α β d) : Matrix β α K :=
  Matrix.of fun y x => (d : K)⁻¹ * (R.num y x : K)

variable {K : Type*} [Field K]

theorem normalized_left (R : Layer α β d) (hd : (d : K) ≠ 0) :
    normalized K R.reverse * normalized K R = 1 := by
  ext x y
  have he := congrArg (fun M : Matrix α α ℤ => (M x y : K)) R.left
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Matrix.smul_apply, smul_eq_mul,
    Int.cast_pow, Int.cast_natCast, Matrix.one_apply, apply_ite (Int.cast : ℤ → K),
    Int.cast_one, Int.cast_zero] at he
  rw [Matrix.mul_apply]
  calc
    _ = ((d : K)⁻¹)^2 * ∑ i, (R.back x i : K) * (R.num i y : K) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [normalized, Layer.reverse, of_apply]
      ring
    _ = _ := by
      rw [he, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd, one_pow, one_mul, Matrix.one_apply]

theorem normalized_right (R : Layer α β d) (hd : (d : K) ≠ 0) :
    normalized K R * normalized K R.reverse = 1 :=
  normalized_left R.reverse hd

variable [Fintype σ] [DecidableEq σ]

/-- Independent copies at the channels, with a possibly different transport
at each copy. -/
noncomputable def joint (K : Type*) [Field K] (R : σ → Layer α β d) :
    Matrix (σ → β) (σ → α) K :=
  Matrix.of fun y x => ∏ i, normalized K (R i) (y i) (x i)

theorem joint_left (R : σ → Layer α β d) (hd : (d : K) ≠ 0) :
    joint K (fun i => (R i).reverse) * joint K R = 1 := by
  ext x y
  have he (i : σ) :
      ∑ t, normalized K (R i).reverse (x i) t * normalized K (R i) t (y i) =
        if x i = y i then 1 else 0 := by
    rw [← Matrix.mul_apply, normalized_left _ hd, Matrix.one_apply]
  rw [Matrix.mul_apply]
  simp only [joint, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : σ => β)
    (fun i t => normalized K (R i).reverse (x i) t * normalized K (R i) t (y i))]
  simp only [he, Fintype.prod_ite_zero, Finset.prod_const_one, Matrix.one_apply, funext_iff]

theorem joint_right (R : σ → Layer α β d) (hd : (d : K) ≠ 0) :
    joint K R * joint K (fun i => (R i).reverse) = 1 :=
  joint_left (fun i => (R i).reverse) hd

omit [DecidableEq σ] in
theorem joint_apply (K : Type*) [Field K] (R : σ → Layer α β d) (y : σ → β) (x : σ → α) :
    joint K R y x = (d : K)⁻¹ ^ Fintype.card σ * ∏ i, (R i).num (y i) (x i) := by
  simp only [joint, normalized, of_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Int.cast_prod]

omit [DecidableEq σ] in
theorem joint_bank {p : ℕ} [Fact p.Prime] [CharP K p] {Λ A B : Type*}
    (N a : ℕ) (input : α → A) (output : β → B) (source : A → Mask)
    (target : Λ → σ → B → Mask) (R : Λ → σ → Layer α β d)
    (l : Λ) (y : σ → β) (x : σ → α) :
    let T := packetBank p N a K input output source target (fun j i => (R j i).num)
      (fun _ _ => (d : K)⁻¹)
    (∏ i, T.transport l i (y i) (x i)) = joint K (R l) y x := rfl

end Singmaster.Packet

