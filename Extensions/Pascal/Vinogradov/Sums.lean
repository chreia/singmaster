module

public import Pascal.Vinogradov.Characters

/-!
# Power sums and the mixed mean value
-/

@[expose] public section

noncomputable section

namespace Singmaster.Vinogradov

open Finset Numeric

variable {k L s N : ℕ}

def cube (s : ℕ) (S : Finset ℕ) := Fintype.piFinset fun _ : Fin s => S

@[simp] theorem mem_cube {S : Finset ℕ} {x : Fin s → ℕ} :
    x ∈ cube s S ↔ ∀ i, x i ∈ S := by simp [cube]

def singletonMoment (k : ℕ) (x : ℕ) (j : Fin k) := x^(j.val+1)

def trig (L : ℕ) (a : Fin k → ℕ) (S : Finset ℕ) : ℂ :=
  ∑ x ∈ S, charVec L a (singletonMoment k x)

def blockSum (L : ℕ) (a : Fin k → ℕ) (G : Finset (Fin k → ℕ)) : ℂ :=
  ∑ x ∈ G, charVec L a (moment k x)

def combined (k : ℕ) {s : ℕ} (xy : (Fin k → ℕ) × (Fin s → ℕ)) :=
  moment k xy.1 + moment k xy.2

def mixed (G : Finset (Fin k → ℕ)) (s : ℕ) (S : Finset ℕ) :=
  energy (G ×ˢ cube s S) (combined k)

theorem charVec_sum {ι : Type*} (L : ℕ) (a : Fin k → ℕ)
    (S : Finset ι) (m : ι → Fin k → ℕ) :
    charVec L a (∑ i ∈ S, m i) = ∏ i ∈ S, charVec L a (m i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [charVec, Fejer.char_zero]
  | insert i S hi ih => rw [sum_insert hi, charVec_add, ih, prod_insert hi]

theorem trig_pow (L : ℕ) (a : Fin k → ℕ) (S : Finset ℕ) (s : ℕ) :
    (trig L a S)^s = ∑ x ∈ cube s S, charVec L a (moment k x) := by
  rw [trig, sum_pow']
  refine sum_congr rfl (fun x _ => ?_)
  rw [← charVec_sum L a _ (fun i => singletonMoment k (x i))]
  congr 1
  ext j
  exact Fintype.sum_apply (M := fun _ => ℕ) j (fun i => singletonMoment k (x i))

theorem block_trig (L : ℕ) (a : Fin k → ℕ) (G : Finset (Fin k → ℕ))
    (s : ℕ) (S : Finset ℕ) :
    blockSum L a G * (trig L a S)^s =
      ∑ x ∈ G ×ˢ cube s S, charVec L a (combined k x) := by
  rw [sum_product, trig_pow, blockSum, sum_mul]
  simp_rw [mul_sum, combined, charVec_add]

theorem moment_le {x : Fin s → ℕ} (hx : x ∈ tuples s N) (hN : 0 < N) (j : Fin k) :
    moment k x j ≤ s*N^k := by
  refine (sum_le_sum (s := univ) (f := fun i => x i^(j.val+1)) (g := fun _ => N^k)
    (fun i _ => ?_)).trans (by simp)
  exact (Nat.pow_le_pow_left (mem_tuples.mp hx i).le _).trans
    (Nat.pow_le_pow_right hN j.isLt)

theorem mean_eq (s k : ℕ) (hN : 0 < N) (hL : s*N^k < L) :
    (∑ a ∈ tuples k L, ‖trig L a (range N)‖^(2*s)) = (L:ℝ)^k * J k s N := by
  simp_rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow _ s, trig_pow]
  exact energy_formula (tuples s N) (moment k) (fun _ hx j => (moment_le hx hN j).trans_lt hL)

theorem mixed_eq {G : Finset (Fin k → ℕ)} {S : Finset ℕ}
    (hN : 0 < N) (hL : (k+s)*N^k < L) (hG : G ⊆ tuples k N) (hS : S ⊆ range N) :
    (∑ a ∈ tuples k L, ‖blockSum L a G‖^2 * ‖trig L a S‖^(2*s)) =
      (L:ℝ)^k * mixed G s S := by
  simp_rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow _ s, ← mul_pow, ← norm_mul, block_trig]
  apply energy_formula
  intro xy hxy j
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hy' : xy.2 ∈ tuples s N :=
    mem_tuples.mpr (fun i => mem_range.mp (hS (mem_cube.mp hy i)))
  rw [Nat.add_mul] at hL
  exact (Nat.add_le_add (moment_le (hG hx) hN j) (moment_le hy' hN j)).trans_lt hL

end Singmaster.Vinogradov
