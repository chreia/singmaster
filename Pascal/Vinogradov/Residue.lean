module

public import Pascal.Vinogradov.Collision
public import Mathlib.Analysis.MeanInequalities

/-!
# Concentrating the remaining variables in one residue class
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

open Finset

variable {p k N L s M : ℕ}

theorem residue_power (p n : ℕ) (f : ℕ → ℂ) :
    (p:ℝ)*‖∑ i ∈ range p, f i‖^n ≤ (p:ℝ)^n * ∑ i ∈ range p, ‖f i‖^n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (range p)
      (f := fun i => ‖f i‖) (p := ((n+1:ℕ):ℝ)) (by exact_mod_cast Nat.succ_pos n)
      (fun _ _ => norm_nonneg _)
    rw [card_range, show ((n+1:ℕ):ℝ)-1 = n by push_cast; ring] at h
    simp_rw [Real.rpow_natCast] at h
    rw [pow_succ' (p:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans h) (Nat.cast_nonneg _)

def residue (N p ξ : ℕ) : Finset ℕ := (range N).filter (fun x => x%p=ξ)

theorem trig_residue (hp : 0 < p) (a : Fin k → ℕ) :
    trig L a (range N) = ∑ i ∈ range p, trig L a (residue N p i) := by
  exact (sum_fiberwise_of_maps_to (s := range N) (t := range p) (g := fun x => x%p)
    (fun x _ => mem_range.mpr (Nat.mod_lt x hp)) _).symm

theorem residue_step (hp : 0 < p) (hN : 0 < N) (hL : (k+s)*N^k < L)
    (hh : ∀ ξ < p, mixed (good k N p) s (residue N p ξ) ≤ M) :
    (∑ a ∈ tuples k L, ‖blockSum L a (good k N p)‖^2 * ‖trig L a (range N)‖^(2*s)) ≤
      (p:ℝ)^(2*s)*((L:ℝ)^k * M) := by
  classical
  let G := good k N p
  let w (a : Fin k → ℕ) := ‖blockSum L a G‖^2
  let F (a : Fin k → ℕ) (ξ : ℕ) := trig L a (residue N p ξ)
  have h₁ (a : Fin k → ℕ) :
      (p:ℝ)*(w a * ‖trig L a (range N)‖^(2*s)) ≤
      (p:ℝ)^(2*s) * ∑ ξ ∈ range p, w a*‖F a ξ‖^(2*s) := by
    rw [trig_residue hp, mul_left_comm, ← mul_sum, mul_left_comm ((p:ℝ)^(2*s))]
    exact mul_le_mul_of_nonneg_left (residue_power _ _ _) (sq_nonneg _)
  have h₂ (ξ) (hξ : ξ ∈ range p) :
      (∑ a ∈ tuples k L, w a*‖F a ξ‖^(2*s)) ≤ (L:ℝ)^k * M := by
    have hS : residue N p ξ ⊆ range N := filter_subset _ _
    have hG : G ⊆ tuples k N := filter_subset _ _
    exact (mixed_eq hN hL hG hS).trans_le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hh ξ (mem_range.mp hξ))) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by exact_mod_cast hp)
  rw [mul_sum]
  apply (sum_le_sum (s := tuples k L) (fun a _ => h₁ a)).trans
  rw [← mul_sum, sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum h₂) (by positivity : 0 ≤ (p:ℝ)^(2*s))).trans_eq
  rw [sum_const, nsmul_eq_mul, card_range, mul_left_comm]

end Singmaster.Vinogradov
