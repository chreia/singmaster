module

public import Pascal.Vinogradov.Basic
public import Pascal.Numeric.FourierKernel

/-!
# Finite Fourier detection of equal moment vectors
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

open Finset Numeric

def charVec {k : ℕ} (L : ℕ) (a z : Fin k → ℕ) : ℂ :=
  ∏ j, eC (a j * ((z j : ℝ) / L))

variable {k L : ℕ}

theorem charVec_add (L : ℕ) (a z y : Fin k → ℕ) :
    charVec L a (z + y) = charVec L a z * charVec L a y := by
  simp only [charVec, Pi.add_apply, Nat.cast_add, add_div, mul_add, eC_add, prod_mul_distrib]

theorem norm_charVec (L : ℕ) (a z : Fin k → ℕ) : ‖charVec L a z‖ = 1 := by
  simp [charVec, norm_prod, norm_eC]

private theorem scalar_orth {x y : ℕ} (hx : x < L) (hy : y < L) :
    ∑ b ∈ range L, eC (b*((x:ℝ)/L)) * (starRingEnd ℂ) (eC (b*((y:ℝ)/L))) =
    if x=y then (L:ℂ) else 0 := by
  simp_rw [← eC_sub, ← mul_sub, ← sub_div]
  by_cases he : x=y
  · subst y
    simp [Fejer.char_zero]
  rw [ite_eq_right he]
  have hm : (x:ℤ)-y ≠ 0 := by omega
  have h' : |(((x:ℤ)-y:ℤ):ℝ)| < L := by
    have hx' : (x:ℝ) < L := by exact_mod_cast hx
    have hy' : (y:ℝ) < L := by exact_mod_cast hy
    push_cast
    exact abs_lt.mpr ⟨by linarith [(Nat.cast_nonneg x : (0:ℝ) ≤ x)],
      by linarith [(Nat.cast_nonneg y : (0:ℝ) ≤ y)]⟩
  have hh := Fejer.series_zero hm h'
  push_cast at hh
  exact hh

theorem vector_orth {x y : Fin k → ℕ} (hx : ∀ j, x j < L) (hy : ∀ j, y j < L) :
    ∑ a ∈ tuples k L, charVec L a x * (starRingEnd ℂ) (charVec L a y) =
    if x=y then (L:ℂ)^k else 0 := by
  unfold charVec tuples
  simp only [map_prod, ← prod_mul_distrib]
  rw [← prod_univ_sum (fun _ : Fin k => range L) (fun j b =>
    eC (b*((x j:ℝ)/L)) * (starRingEnd ℂ) (eC (b*((y j:ℝ)/L))))]
  simp_rw [fun j => scalar_orth (hx j) (hy j)]
  by_cases he : x=y
  · subst y
    simp
  rw [ite_eq_right he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

variable {α : Type*}

def energy (S : Finset α) (m : α → Fin k → ℕ) : ℕ :=
  ((S ×ˢ S).filter fun xy => m xy.1 = m xy.2).card

theorem energy_sum (S : Finset α) (m : α → Fin k → ℕ) :
    energy S m = ∑ x ∈ S, ∑ y ∈ S, if m x = m y then 1 else 0 := by
  rw [energy, ← sum_product (s := S) (t := S) (f := fun xy =>
    if m xy.1 = m xy.2 then (1:ℕ) else 0), ← sum_filter, sum_const]
  simp

theorem energy_formula (S : Finset α) (m : α → Fin k → ℕ)
    (h : ∀ x ∈ S, ∀ j, m x j < L) :
    (∑ a ∈ tuples k L, ‖∑ x ∈ S, charVec L a (m x)‖^2) = (L:ℝ)^k * energy S m := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul,
    mul_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [sum_comm, energy_sum, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [vector_orth (h y hy) (h x hx)]
  by_cases hxy : m x = m y
  · simp [hxy]
  simp [hxy,Ne.symm hxy]

end Singmaster.Vinogradov
