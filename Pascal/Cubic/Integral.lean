module

public import Pascal.Cubic.Rank

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Finset
open scoped Matrix.Norms.Operator

structure Mon (Φ : Vec →ₐ[ℝ] Mat) (B : ℝ) (v : Vec) (d : ℕ) : Prop where
  integral : ∀ i, ∃ a : ℤ, v i = a
  bound : ‖Φ v‖ ≤ B^d

def degree : Idx → ℕ := ![3,3,0,1,1,2,2,2]

namespace Mon

variable {Φ : Vec →ₐ[ℝ] Mat} {B : ℝ} {x y u v : Vec} {d e : ℕ}

theorem one : Mon Φ B 1 0 where
  integral := fun _ => ⟨1, by simp⟩
  bound := by simp

theorem mul (hx : Mon Φ B x d) (hy : Mon Φ B y e) : Mon Φ B (x*y) (d+e) where
  integral := by
    intro i
    obtain ⟨a,ha⟩ := hx.integral i
    obtain ⟨b,hb⟩ := hy.integral i
    exact ⟨a*b, by simp [ha,hb]⟩
  bound := by
    rw [map_mul, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul hx.bound hy.bound (norm_nonneg _)
      ((norm_nonneg _).trans hx.bound))

theorem pow (hx : Mon Φ B x d) (k : ℕ) : Mon Φ B (x^k) (d*k) where
  integral := by
    intro i
    obtain ⟨a,ha⟩ := hx.integral i
    exact ⟨a^k, by simp [ha]⟩
  bound := by
    rw [map_pow, pow_mul]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hx.bound _)

theorem cubic (hx : Mon Φ B x 1) (hy : Mon Φ B y 1) (hu : u ∈ deg3 x y) :
    Mon Φ B u 3 := by
  simp only [deg3, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact hx.pow 3
  · exact (hx.pow 2).mul hy
  · exact hx.mul (hy.pow 2)
  · exact hy.pow 3

theorem columns (hx : Mon Φ B x 1) (hy : Mon Φ B y 1) (hu : u ∈ deg3 x y)
    (hv : v ∈ deg3 x y) (j : Idx) : Mon Φ B (pair x y u v j) (degree j) := by
  fin_cases j
  · exact hx.cubic hy hv
  · exact hx.cubic hy hu
  · exact one
  · exact hx
  · exact hy
  · exact hx.pow 2
  · exact hx.mul hy
  · exact hy.pow 2

end Mon

theorem integral_bound {F : Idx → Vec} (h : ∀ i j, ∃ a : ℤ, F j i = a)
    (hd : (evalM F).det ≠ 0) : 1 ≤ |(evalM F).det| := by
  choose f hf using h
  let A : Matrix Idx Idx ℤ := .of f
  have he : (A.det:ℝ) = (evalM F).det := by
    rw [Int.cast_det]
    congr 1
    ext i j
    exact (hf i j).symm
  rw [← he] at hd ⊢
  have h₀ : A.det ≠ 0 := by exact_mod_cast hd
  have h₁ : 1 ≤ |A.det| := by rw [le_abs]; omega
  exact_mod_cast h₁

theorem deg_bound {A : Mat} {B : ℝ} (h : ∀ i j, |A i j| ≤ B ^ degree j) :
    |A.det| ≤ 40320 * B^14 := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hv : (∑ _ : Equiv.Perm Idx, B^14) = 40320 * B^14 := by
    norm_num [Fintype.card_perm, Idx, Nat.factorial]
  rw [← hv]
  refine Finset.sum_le_sum (fun σ _ => ?_)
  rw [abs_mul, sign_abs, one_mul, Finset.abs_prod]
  rw [show (14:ℕ) = ∑ i, degree i by decide, ← prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => h _ j)

end Singmaster.Cubic

