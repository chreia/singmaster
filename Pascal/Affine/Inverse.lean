module

public import Pascal.Affine.Family
public import Pascal.Grid.Restrict
public import Pascal.Products.Roots
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Inversion modulo a thickened rectangular grid

Every maximal ideal above the two grid equations contains one explicit
linear factor of each. Thus a polynomial nonzero on all grid points
already has an inverse modulo any powers of the two equations.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial
open Singmaster.Grid (xy atPoint)
open Singmaster.Products (P)

variable {K : Type*} [Field K] {m n d : ℕ} {I : Ideal (Poly K)}

/-- The d-th power of the product on a single axis. -/
def axis (K : Type*) [Field K] (i : Fin 2) (m d : ℕ) : Poly K :=
  P m (X i : Poly K) ^ d

def misses (m n : ℕ) (f : Poly K) : Prop :=
  ∀ x < m, ∀ y < n, atPoint (x : K) (y : K) f ≠ 0

theorem point_mod {x y : K} (hx : X 0 - C x ∈ I) (hy : X 1 - C y ∈ I) (f : Poly K) :
    Ideal.Quotient.mk I f = Ideal.Quotient.mk I (C (atPoint x y f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,hp,hq,map_add,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul, hp, map_mul, map_mul, map_mul, Grid.atPoint_X]
    apply congrArg (_ * ·)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact Ideal.Quotient.eq.mpr hx
    · exact Ideal.Quotient.eq.mpr hy

theorem axis_mem_prime (hI : I.IsPrime) {i : Fin 2}
    (hx : axis K i m d ∈ I) :
    ∃ x < m, X i - C (x : K) ∈ I := by
  have hp := hI.mem_of_pow_mem d hx
  unfold P at hp
  let _ := hI
  obtain ⟨x,hx',hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
  exact ⟨x, Finset.mem_range.mp hx', by rwa [map_natCast]⟩

theorem grid_unit {f : Poly K} (hf : misses m n f) (h₀ : axis K 0 m d ∈ I)
    (h₁ : axis K 1 n d ∈ I) (hmem : f ∈ I) : 1 ∈ I := by
  rw [← Ideal.eq_top_iff_one]
  by_contra h
  obtain ⟨J,hm,hij⟩ := I.exists_le_maximal h
  obtain ⟨x,hx,hx'⟩ := axis_mem_prime hm.isPrime (hij h₀)
  obtain ⟨y,hy,hy'⟩ := axis_mem_prime hm.isPrime (hij h₁)
  have hc : C (atPoint (x : K) (y : K) f) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← point_mod hx' hy' f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hij hmem)
  have hu : IsUnit (C (atPoint (x : K) (y : K) f) : Poly K) :=
    (isUnit_iff_ne_zero.mpr (hf x hx y hy)).map C
  obtain ⟨u,hu⟩ := hu.exists_left_inv
  apply (J.ne_top_iff_one.mp hm.ne_top)
  rw [← hu]
  exact J.mul_mem_left _ hc

theorem grid_inverse {f : Poly K} (hf : misses m n f) (d : ℕ) :
    ∃ H A B : Poly K, 1 = H*f + (A*axis K 0 m d + B*axis K 1 n d) := by
  let J : Ideal (Poly K) := Ideal.span {f,axis K 0 m d,axis K 1 n d}
  have h : 1 ∈ J := grid_unit (d := d) hf (Ideal.subset_span (by simp))
    (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  obtain ⟨H, R, hR, h₁⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨A, B, h₂⟩ := Ideal.mem_span_pair.mp hR
  exact ⟨H, A, B, h₁.trans (by rw [h₂])⟩

theorem cancel_grid {f g : Poly K} (hf : misses m n f) (h₀ : axis K 0 m d ∈ I)
    (h₁ : axis K 1 n d ∈ I) (hfg : f*g ∈ I) : g ∈ I := by
  obtain ⟨H,A,B,he⟩ := grid_inverse hf d
  have ht : H*(f*g) + (A*g*axis K 0 m d + B*g*axis K 1 n d) ∈ I :=
    I.add_mem (I.mul_mem_left _ hfg)
      (I.add_mem (I.mul_mem_left _ h₀) (I.mul_mem_left _ h₁))
  convert ht using 1
  calc
    g = 1*g := (one_mul g).symm
    _ = _ := by rw [he]; ring

end Singmaster.Affine

