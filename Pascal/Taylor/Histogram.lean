module

public import Pascal.Taylor.Approx
public import Pascal.Vinogradov.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Power sums and the moment histogram

The s-th power of the short exponential sum is a sum against a histogram
on the box of possible moments. Its squared Euclidean norm is exactly
the Vinogradov mean value.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Singmaster.Vinogradov Finset

def length (s H r : ℕ) := (s+1) * H^r

def box (k s H : ℕ) :=
  Fintype.piFinset fun i : Fin k => range (length s H (i.val+1))

def hist (s H : ℕ) {k : ℕ} (y : Fin k → ℕ) :=
  ((tuples s H).filter fun x => moment k x = y).card

def character {k : ℕ} (α : Fin k → ℝ) (y : Fin k → ℕ) : ℂ :=
  eC (∑ i, y i * α i)

def short (H : ℕ) {k : ℕ} (α : Fin k → ℝ) : ℂ :=
  ∑ u ∈ range H, character α (fun i => u^(i.val+1))

variable {k s H : ℕ}

theorem moment_mem {x : Fin s → ℕ} (hH : 0 < H) (hx : x ∈ tuples s H) :
    moment k x ∈ box k s H := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_range.mpr
  calc
    _ ≤ ∑ _ : Fin s, H^(i.val+1) :=
      sum_le_sum fun j _ => Nat.pow_le_pow_left (mem_tuples.mp hx j).le _
    _ = s*H^(i.val+1) := by simp
    _ < length s H (i.val+1) := by unfold length; rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right (by positivity)

theorem moment_total (k : ℕ) : ∑ i : Fin k, (i.val+1) = K k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  have h := sum_range_id (k+1)
  rw [sum_range_succ', Nat.add_zero, Nat.add_sub_cancel,Nat.mul_comm (k+1)] at h
  exact h

theorem length_prod (k s H : ℕ) : ∏ i : Fin k, length s H (i.val+1) =
    (s+1)^k * H^(K k) := by
  unfold length
  rw [prod_mul_distrib,prod_const, prod_pow_eq_pow_sum,card_univ,Fintype.card_fin, moment_total]

theorem box_card (k s H : ℕ) : (box k s H).card = (s+1)^k * H^(K k) := by
  simp only [box, Fintype.card_piFinset,card_range,length_prod]

theorem sum_hist_sq (k s : ℕ) (hH : 0 < H) :
    ∑ y ∈ box k s H, hist s H y ^ 2 = J k s H := by
  let A := tuples s H
  let B := (A ×ˢ A).filter fun xy => moment k xy.1 = moment k xy.2
  have h : ∀ x ∈ B, moment k x.1 ∈ box k s H :=
    fun x hx => moment_mem hH (mem_product.mp (mem_filter.mp hx).1).1
  have hc (y : Fin k → ℕ) :
      B.filter (fun xy => moment k xy.1 = y) =
       (A.filter fun x => moment k x = y) ×ˢ (A.filter fun x => moment k x = y) := by
    ext ⟨x,z⟩
    simp only [B, mem_filter,mem_product]
    aesop
  have he := sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
  simp only [hc, card_product, sum_const,nsmul_eq_mul,mul_one] at he
  simp only [hist,pow_two]
  exact he

theorem eC_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    eC (∑ i ∈ t, f i) = ∏ i ∈ t, eC (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Fejer.char_zero
  | @insert a t ha ih => rw [sum_insert ha, prod_insert ha, eC_add, ih]

theorem character_moment (α : Fin k → ℝ) (x : Fin s → ℕ) :
    character α (moment k x) =
      ∏ j, character α (fun i => x j ^(i.val+1)) := by
  simp only [character,moment,Nat.cast_sum,sum_mul]
  rw [sum_comm, eC_sum]

theorem short_pow (hH : 0 < H) (s : ℕ) (α : Fin k → ℝ) :
    short H α ^ s = ∑ y ∈ box k s H, (hist s H y : ℂ) * character α y := by
  have h : ∀ x ∈ tuples s H, moment k x ∈ box k s H := fun _ => moment_mem hH
  calc
    _ = ∑ x ∈ tuples s H, character α (moment k x) := by
      simp only [character_moment, tuples]
      rw [sum_prod_piFinset (range H) (fun (_ : Fin s) u =>
        character α (fun i => u^(i.val+1))), prod_const,card_univ,Fintype.card_fin]
      rfl
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to h]
      apply sum_congr rfl
      intro y _
      rw [hist, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => congrArg (character α) (mem_filter.mp hx).2

end Singmaster.Taylor
