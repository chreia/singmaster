module

public import Pascal.Decoder.Order

/-!
# Inverse jets

Inverting only in the increment variables gives a degree at most the
truncation order. This is independent of the degree of the input.
-/

@[expose] public section

namespace Singmaster.Decoder

open Majority MvPolynomial

variable {K σ : Type*} [Field K]

theorem inverse_jet {θ : σ → ℕ} (hθ : ∀ s, 0 < θ s)
    {f : MvPolynomial σ K} (hf : constantCoeff f ≠ 0) (d : ℕ) :
    ∃ g, Weighted θ d g ∧ g * f - 1 ∈ orderIdeal K θ (d + 1) := by
  let u : MvPolynomial σ K := C (constantCoeff f)⁻¹
  let z := 1 - u * f
  have hz : z ∈ orderIdeal K θ 1 := by
    apply orderIdeal.mem_one hθ
    simp only [z, u, map_sub, map_one, map_mul, constantCoeff_C, inv_mul_cancel₀ hf, sub_self]
  have hp : z ^ (d+1) ∈ orderIdeal K θ (d + 1) := by
    simpa only [Nat.mul_one] using
      orderIdeal.power θ 1 (d + 1) (Ideal.pow_mem_pow hz (d + 1))
  let H := (∑ i ∈ Finset.range (d + 1), z ^ i) * u
  have he : H * f = 1 - z ^ (d + 1) := by
    rw [show H * f = (∑ i ∈ Finset.range (d + 1), z ^ i) * (1 - z) by
      rw [show 1 - z = u * f from sub_sub_cancel _ _, ← mul_assoc]]
    exact geom_sum_mul_neg z _
  obtain ⟨g, hg, h⟩ := orderIdeal.truncate θ d H
  refine ⟨g, hg, ?_⟩
  have h₁ : H * f - 1 ∈ orderIdeal K θ (d + 1) := by
    rw [he, sub_right_comm, sub_self]
    exact Ideal.sub_mem _ (Ideal.zero_mem _) hp
  simpa only [sub_mul, sub_sub_sub_cancel_left] using
    Ideal.sub_mem _ h₁ (Ideal.mul_mem_right f _ h)

end Singmaster.Decoder
