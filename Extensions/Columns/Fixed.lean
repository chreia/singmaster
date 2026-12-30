module

public import Columns.Tail
public import Columns.Tangents
public import Columns.Exclusive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finiteness for two fixed columns from short integral tangents

For a pair k < m the exclusive critical value gives a lower bound
linear in the larger row on the second component of every nonzero
integral tangent. A short tangent would have that component bounded
by the smaller row times a power 1/(m+1) of the larger. Comparing
powers bounds the smaller row, hence the common entry.
-/

@[expose] public section

namespace Singmaster.Affine

open Finset Polynomial Column

variable {t n N k m : ℕ}

private theorem column_eq (x : Left t n k) (y : Left t N m) :
    (scaled k m).eval (n:ℤ) = (scaled m k).eval (N:ℤ) := by
  simp only [scaled,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,x.1.2.2,y.1.2.2,Nat.cast_mul]
  ring

private theorem noncritical (x : Left t n k) (m : ℕ) :
    (scaled k m).derivative.eval (n:ℤ) ≠ 0 := by
  intro h
  have h' : (realPoly (scaled k m)).derivative.eval (n:ℝ) = 0 := by
    rw [derivative_map,eval_map,eval₂_at_natCast,h,map_zero]
  rw [scaled_real,derivative_C_mul,eval_mul,eval_C] at h'
  have hm : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  exact mul_ne_zero hm (no_root_after x.1.1
    (Nat.cast_le.mpr ((Nat.sub_le _ _).trans x.1.2.1.le))) h'

private theorem power_bound (x : Left t n k) (y : Left t N m) :
    N^m ≤ (2*m)^m * n^k := by
  have hside := y.2
  calc
    _ ≤ (2 * (N + 1 - m)) ^ m := Nat.pow_le_pow_left (by omega) m
    _ = 2^m * (N + 1 - m)^m := Nat.mul_pow _ _ _
    _ ≤ 2^m * N.descFactorial m :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N m)
    _ ≤ 2^m * (m^m * n^k) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,y.1.2.2,← x.1.2.2]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.factorial_le_pow _) (Nat.choose_le_pow n k))
    _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]

private theorem bounded {v C A : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hp : N^m ≤ A*n^k)
    (hkm : k < m) (hlo : n ≤ C*v) (hhi : v^(m+1) ≤ n*N^(m+1)) :
    N ≤ A^m*(C^(m+1))^k := by
  have hmain : n^m ≤ C^(m+1)*N^(m+1) := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = n^(m+1) := (Nat.pow_succ ..).symm
      _ ≤ (C*v)^(m+1) := Nat.pow_le_pow_left hlo _
      _ ≤ _ := by
        rw [Nat.mul_pow]
        exact (Nat.mul_le_mul_left _ hhi).trans_eq (by ring)
  have hdeg : (m+1)*k+1 ≤ m*m := by nlinarith [Nat.mul_le_mul_left (m+1) hkm]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N^((m+1)*k) from Nat.pow_pos hN)
  calc
    _ = N^((m+1)*k+1) := (Nat.pow_succ' ..).symm
    _ ≤ N^(m*m) := Nat.pow_le_pow_right hN hdeg
    _ = (N^m)^m := Nat.pow_mul ..
    _ ≤ (A*n^k)^m := Nat.pow_le_pow_left hp _
    _ ≤ _ := by
      rw [Nat.mul_pow,Nat.pow_right_comm n k m]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmain k)).trans_eq
        (by rw [Nat.mul_pow (C^(m+1)),Nat.mul_assoc,Nat.pow_mul])

/-- The second coordinate is bounded at positive integral solutions
whose growth relation has strictly unequal exponents, provided the
first polynomial has an exclusive critical value. -/
theorem Column.second_bounded (h : IntegralTangents) {f g : ℤ[X]}
    (hf : f.natDegree ≠ 0) (hg : g.natDegree ≠ 0) {ξ : ℝ}
    (hξ : (realPoly f).derivative.eval ξ = 0)
    (hc : (realPoly (critical g)).eval ((realPoly f).eval ξ) ≠ 0)
    (hkm : k < m) (A : ℕ) :
    ∃ H : ℕ, ∀ n N : ℕ, 0 < N → N^m ≤ A*n^k →
      f.derivative.eval (n:ℤ) ≠ 0 → f.eval (n:ℤ) = g.eval (N:ℤ) → N ≤ H := by
  obtain ⟨C,M,hlo⟩ := tangent_lower hf hg hξ hc
  obtain ⟨R,hhi⟩ := h f g (m+1) (by omega)
  refine ⟨A + R + M + A^m*(C^(m+1))^k,fun n N hN hp hd e => ?_⟩
  rcases le_or_gt n N with hn | hn
  · have hsmall : N ≤ A := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < N^k from Nat.pow_pos hN)
      rw [← Nat.pow_succ']
      exact (Nat.pow_le_pow_right hN hkm).trans
        (hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)))
    omega
  rcases le_or_gt n (max R M) with hsmall | hlarge
  · omega
  obtain ⟨u,v,hu,ht,hv⟩ := hhi n N (by omega) hN hn.le e
  have hv' : v ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at ht
    exact (mul_ne_zero hd (hu.resolve_right (not_not.mpr hz))) ht
  exact (bounded (hN.trans hn) hN hp hkm (hlo n N u v (by omega) hv' hd e ht) hv).trans
    (Nat.le_add_left _ _)

/-- Finiteness for two prescribed nontrivial columns. -/
theorem fixedPairs_of_integralTangents (h : IntegralTangents) : FixedPairs := by
  intro k m hk hkm
  let f := scaled k m
  let g := scaled m k
  obtain ⟨ξ,hξ,hc⟩ := scaled_point hk hkm
  have hf : f.natDegree ≠ 0 := by dsimp [f]; rw [scaled_degree]; omega
  have hg : g.natDegree ≠ 0 := by dsimp [g]; rw [scaled_degree]; omega
  obtain ⟨H,hH⟩ := second_bounded h hf hg hξ hc hkm ((2*m)^m)
  refine (finite_toSet (range (H^m+1))).subset ?_
  rintro t ⟨n,N,x,y⟩
  have hN := hH n N (y.1.1.trans y.1.2.1) (power_bound x y) (noncritical x m) (column_eq x y)
  apply mem_range.mpr
  rw [← y.1.2.2]
  exact Nat.lt_succ_of_le ((Nat.choose_le_pow N m).trans (Nat.pow_le_pow_left hN m))

end Singmaster.Affine

