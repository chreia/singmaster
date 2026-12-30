module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Balanced sign arrays

A permutation of rows negates any one sign column and leaves the
others fixed. This gives orthogonal columns over the integers and
independent columns after reduction modulo any sufficiently large
prime.
-/

@[expose] public section

namespace Singmaster.Polarization

variable {σ ι : Type}

/-- Each coordinate admits an independent reflection of the rows. -/
structure Signs (A : σ → ι → ℤ) : Prop where
  entry (b : σ) (i : ι) : A b i = 1 ∨ A b i = -1
  flip (i : ι) : ∃ e : Equiv.Perm σ, (∀ b, A (e b) i = - A b i) ∧
    ∀ b j, j ≠ i → A (e b) j = A b j

/-- Repeat the full sign cube equally many times. -/
theorem exists_signs [Fintype σ] [Fintype ι] (h : 2^Fintype.card ι ∣ Fintype.card σ) :
    ∃ A : σ → ι → ℤ, Signs A := by
  classical
  obtain ⟨r,hr⟩ := h
  let B := (ι → Bool) × Fin r
  have hc : Fintype.card σ = Fintype.card B := by
    simp [B,hr]
  let e : σ ≃ B := Fintype.equivOfCardEq hc
  let A : σ → ι → ℤ := fun b i => if (e b).1 i then 1 else -1
  refine ⟨A,fun b i => ?_,fun i => ?_⟩
  · unfold A
    split <;> simp
  let f : B → B := fun b => (fun j => if j = i then !(b.1 j) else b.1 j,b.2)
  have hf : Function.Involutive f := by
    intro b
    refine Prod.ext ?_ rfl
    funext j
    by_cases hji : j = i <;> simp [f,hji]
  let g : Equiv.Perm B := ⟨f,f,hf,hf⟩
  have hg (b : B) : g b = f b := rfl
  refine ⟨(e.trans g).trans e.symm,fun b => ?_,fun b j hji => ?_⟩
  · simp [A,hg,f]
    split <;> simp_all
  · simp [A,hg,f,hji]

namespace Signs

variable {A : σ → ι → ℤ} (h : Signs A)
include h

theorem square (b : σ) (i : ι) : A b i ^ 2 = 1 := by
  rcases h.entry b i with e | e <;> rw [e] <;> decide

theorem square_cast (K : Type*) [CommRing K] (b : σ) (i : ι) :
    (A b i : K) ^ 2 = 1 := by
  rw [← Int.cast_pow,h.square,Int.cast_one]

variable [Fintype σ]

theorem orthogonal [DecidableEq ι] (i j : ι) :
    (∑ b, A b i * A b j) = if i = j then (Fintype.card σ : ℤ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [← sq,h.square]
  rw [ite_eq_right hij]
  obtain ⟨e,hi,hj⟩ := h.flip i
  have he : (∑ b, A b i * A b j) = -∑ b, A b i * A b j := by
    calc
      _ = (∑ b, A (e b) i * A (e b) j) := (Equiv.sum_comp e (fun b => A b i*A b j)).symm
      _ = _ := by simp only [hi,hj _ _ (Ne.symm hij),neg_mul,Finset.sum_neg_distrib]
  omega

theorem orthogonal_cast [DecidableEq ι] (K : Type*) [CommRing K] (i j : ι) :
    (∑ b, (A b i:K) * (A b j:K)) = if i = j then (Fintype.card σ : K) else 0 := by
  have he := congrArg (Int.cast : ℤ → K) (h.orthogonal i j)
  simpa only [Int.cast_sum,Int.cast_mul,apply_ite,Int.cast_natCast,Int.cast_zero] using he


/-- Orthogonality provides a left inverse on the sign columns. -/
theorem columns_independent [Fintype ι] (K : Type*) [Field K] (hn : (Fintype.card σ:K) ≠ 0) :
    LinearIndependent K (fun i b => (A b i : K)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hz (b : σ) : (∑ j, c j * (A b j : K)) = 0 := by
    simpa [Finset.sum_apply] using congrFun hc b
  have hsum : (∑ b, (∑ j, c j * (A b j : K)) * (A b i:K)) = 0 := by
    simp [hz]
  simp only [Finset.sum_mul,mul_assoc] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum,h.orthogonal_cast] at hsum
  simpa [mul_ite,hn] using hsum

theorem mod_independent [Fintype ι] [Nonempty σ] {p : ℕ} [Fact p.Prime]
    (hp : Fintype.card σ < p) :
    LinearIndependent (ZMod p) (fun i b => (A b i : ZMod p)) := by
  refine h.columns_independent (ZMod p) ?_
  intro hz
  exact hp.not_ge (Nat.le_of_dvd Fintype.card_pos (ZMod.natCast_eq_zero_iff _ _ |>.mp hz))

end Signs
end Singmaster.Polarization

