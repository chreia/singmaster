module

public import Bridge.Height

/-!
# The factors outside one tested slot

A single word estimate pays for both possibilities. In one case the
distinguished and tested positions agree. In the other, deleting the
tested slot removes a copy of the helper stack.
-/

@[expose] public section
open Finset
noncomputable section
namespace Singmaster.Arithmetic

variable {V R : Type} {X : V → Type} {m : ℕ} [CommSemiring R]

def rest (u : V) (C U : Arr X R) (i : Fin m) (b : Bool) : Arr (Tagged m X) R :=
  fun z =>
    if decide ((z u).2 = i) = b then
      ∏ j ∈ univ.erase i, (if j = (z u).2 then C else U) (fun v => (z v).1 j)
    else 0

def insertSlot (i : Fin m) (v : V) (x : X v × Tagged m X v) : Tagged m X v :=
  (Function.update x.2.1 i x.1, x.2.2)

theorem restore_slot (u : V) (C U : Arr X R) (i : Fin m) (b : Bool) :
    pair U (rest u C U i b) =
      fun x => (if decide ((x u).2.2 = i) = b then 1 else 0) *
        marked m u (if b then U else C) U (fun v => insertSlot i v (x v)) := by
  funext z
  unfold pair rest marked stack insertSlot pattern
  by_cases h : decide ((z u).2.2 = i) = b
  · rw [ite_eq_left h, ite_eq_left h, one_mul,← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · by_cases hi : (z u).2.2 = i <;> simp_all [Ne.symm]
    · apply prod_congr rfl
      intro j hj
      have hj' := (mem_erase.mp hj).1
      by_cases hi : (z u).2.2 = i <;> simp_all [Function.update_of_ne]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul,mul_zero]

theorem reduce_rest (p : ℕ) (u : V) (C U : Arr X ℤ) (i : Fin m) (b : Bool) :
    reduce p (rest u C U i b) = rest u (reduce p C) (reduce p U) i b := by
  funext z
  unfold reduce rest
  split
  · rw [Int.cast_prod]
    exact prod_congr rfl fun j _ => by split <;> rfl
  · exact Int.cast_zero

theorem rest_permute (u : V) (C U : Arr X R) (i : Fin m) (b : Bool)
    (σ : Equiv.Perm (Fin m)) (z : ∀ v, Tagged m X v) (e : V → Fin m)
    (he : e u = σ.symm (z u).2) :
    rest u C U i b (fun v => ((z v).1 ∘ σ, e v)) = rest u C U (σ i) b z := by
  unfold rest
  simp only [he, Equiv.symm_apply_eq]
  split
  · refine prod_bij' (fun j _ => σ j) (fun j _ => σ.symm j) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simpa using hj
    · intro j hj
      simpa [Equiv.symm_apply_eq] using hj
    · intros; simp
    · intros; simp
    · intro j _
      simp [Equiv.eq_symm_apply]
  · rfl

namespace Stage
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {s : Stage V}

theorem cost_rest (u : V) {C U : Arr X ℤ} (hu : U ≠ 0) {K : ℝ}
    (hk : 0 ≤ K) (h : s.cost (marked m u C U) ≤ m*s.cost U + K)
    (i : Fin m) (b : Bool) :
    s.cost (rest u C U i b) ≤ (m-1 : ℕ)*s.cost U + K := by
  by_cases hz : rest u C U i b = 0
  · rw [hz, cost_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (s.cost_nonneg _)) hk
  have hb : s.cost (marked m u (if b then U else C) U) ≤ m*s.cost U + K := by
    cases b
    · exact h
    · have h' := s.cost_select (fun v (z : Tagged m X v) => z.1) (power m U)
      rw [cost_power] at h'
      unfold marked stack pattern
      simp only [ite_true,ite_self]
      unfold power at h'
      exact h'.trans (le_add_of_nonneg_right hk)
  have hp : s.cost (pair U (rest u C U i b)) ≤ m*s.cost U + K := by
    rw [restore_slot]
    exact (s.cost_weight u (insertSlot i)
      (fun z => if decide (z.2.2 = i) = b then 1 else 0)
      (marked m u (if b then U else C) U)).trans hb
  rw [cost_pair hu hz] at hp
  rw [Nat.cast_sub (by have := i.isLt; omega),Nat.cast_one]
  linarith

end Stage
end Singmaster.Arithmetic
