module

public import Pascal.Cubic.Columns
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Submodule Module

def line (x y : Vec) : Set Vec := {1,x,y}

def quad {R : Type} [Semiring R] (x y : R) : Fin 6 → R := ![1,x,y,x^2,x*y,y^2]

def deg3 (x y : Vec) : Set Vec := {x^3,x^2*y,x*y^2,y^3}

def upto (x y : Vec) : Set Vec := Set.range (quad x y) ∪ deg3 x y

def pair (x y u v : Vec) : Idx → Vec := Fin.cons v (Fin.cons u (quad x y))

theorem quad_set (x y : Vec) :
    Set.range (quad x y) = {1,x,y,x^2,x*y,y^2} := by
  ext z
  simp [quad, eq_comm, or_comm, or_left_comm, or_assoc]

theorem mem_line_x (x y : Vec) : x ∈ span ℝ (line x y) :=
  subset_span (by simp [line])

theorem mul_span {A B T : Set Vec} {a b : Vec} (ha : a ∈ span ℝ A) (hb : b ∈ span ℝ B)
    (m : ∀ x y, x ∈ A → y ∈ B → x*y ∈ T) : a*b ∈ span ℝ T := by
  refine span_induction₂ (p:=fun x y _ _ => x*y ∈ span ℝ T) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · exact fun x y hx hy => subset_span (m x y hx hy)
  · simp
  · simp
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact add_mem hy hz
  · intro c x y _ _ h
    rw [smul_mul_assoc]
    exact smul_mem _ _ h
  · intro c x y _ _ h
    rw [mul_smul_comm]
    exact smul_mem _ _ h

theorem mul_lin {x y a b : Vec} (ha : a ∈ span ℝ (line x y)) (hb : b ∈ span ℝ (line x y)) :
    a*b ∈ span ℝ (Set.range (quad x y)) := by
  refine mul_span ha hb ?_
  intro A B hA hB
  rw [quad_set]
  simp only [line, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
  rcases hA with rfl|rfl|rfl <;> rcases hB with rfl|rfl|rfl <;> simp [sq, mul_comm]

set_option maxHeartbeats 500000 in
theorem mul_quad {x y a b : Vec} (ha : a ∈ span ℝ (line x y))
    (hb : b ∈ span ℝ (Set.range (quad x y))) :
    a*b ∈ span ℝ (upto x y) := by
  refine mul_span ha hb ?_
  intro A B hA hB
  rw [upto, quad_set]
  rw [quad_set] at hB
  simp only [line, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
  rcases hA with rfl|rfl|rfl <;> rcases hB with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [deg3, pow_succ, mul_comm, mul_left_comm]

def subcols : Fin 6 → Idx := ![0,1,4,2,5,6]

theorem subcols_inj : Function.Injective subcols := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem scaled_quad {x y z w : Vec} (hy : x*z ∈ span ℝ (line x y))
    (hw : x*w ∈ span ℝ (line x y)) (j : Fin 6) :
    x^2 * cols z w (subcols j) ∈ span ℝ (Set.range (quad x y)) := by
  have hx := mem_line_x x y
  fin_cases j
  · convert mul_lin hx hx using 1
    change x^2 * 1 = _
    ring
  · convert mul_lin hx hy using 1
    change x^2 * z = _
    ring
  · convert mul_lin hx hw using 1
    change x^2 * w = _
    ring
  · convert mul_lin hy hy using 1
    change x^2 * z^2 = _
    ring
  · convert mul_lin hy hw using 1
    change x^2 * (z*w) = _
    ring
  · convert mul_lin hw hw using 1
    change x^2 * w^2 = _
    ring

theorem scaled_cubic {x y z w : Vec} (hy : x*z ∈ span ℝ (line x y))
    (hw : x*w ∈ span ℝ (line x y)) (j : Idx) :
    x^3 * cols z w j ∈ span ℝ (upto x y) := by
  have hx := mem_line_x x y
  have h (k : Fin 6) : x^3 * cols z w (subcols k) ∈ span ℝ (upto x y) := by
    rw [pow_succ', mul_assoc]
    exact mul_quad hx (scaled_quad hy hw k)
  fin_cases j
  · exact h 0
  · exact h 1
  · exact h 3
  · convert mul_quad hy (mul_lin hy hy) using 1
    change x^3 * z^3 = _
    ring
  · exact h 2
  · exact h 4
  · exact h 5
  · convert mul_quad hy (mul_lin hw hw) using 1
    change x^3 * (z*w^2) = _
    ring

end Singmaster.Cubic



