module

public import Pascal.Cubic.Identity
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix Finset

variable {ι : Type} {B δ : ℝ}

theorem product_bound (f : ι → ℝ) (h : ∀ i, |f i| ≤ B) (s : Finset ι) :
    |∏ i ∈ s, f i| ≤ B^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ', abs_mul]
    exact mul_le_mul (h i) ih (abs_nonneg _) ((abs_nonneg _).trans (h i))

theorem product_change (f g : ι → ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ B)
    (hd : ∀ i, |f i - g i| ≤ δ) (s : Finset ι) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (2*B)^s.card * δ := by
  classical
  have hp : 0 ≤ B := by linarith
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, pow_succ']
    have h : |∏ j ∈ s, f j| ≤ (2*B)^s.card :=
      product_bound f (fun j => (hf j).trans (by linarith)) _
    rw [show f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
      (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have ha := mul_le_mul (hd i) h (abs_nonneg _) hδ
    have hb := mul_le_mul (hg i) ih (abs_nonneg _) hp
    have hc := mul_le_mul_of_nonneg_right hB (show 0 ≤ δ * (2*B)^s.card by positivity)
    linarith

variable [DecidableEq ι] [Fintype ι]

theorem sign_abs (σ : Equiv.Perm ι) :
    |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem det_bound (A : Matrix ι ι ℝ) (h : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hv : (∑ _ : Equiv.Perm ι, B ^ Fintype.card ι) =
      (Fintype.card ι).factorial * B ^ Fintype.card ι := by
    simp [Fintype.card_perm]
  rw [← hv]
  refine Finset.sum_le_sum (fun σ _ => ?_)
  rw [abs_mul, sign_abs, one_mul]
  simpa using product_bound (fun i => A (σ i) i) (fun i => h _ _) univ

theorem det_change (A C : Matrix ι ι ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ i j, |A i j| ≤ B) (hg : ∀ i j, |C i j| ≤ B)
    (hd : ∀ i j, |A i j - C i j| ≤ δ) :
    |A.det - C.det| ≤ (Fintype.card ι).factorial * ((2*B) ^ Fintype.card ι * δ) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hv : (∑ _ : Equiv.Perm ι, (2*B)^Fintype.card ι * δ) =
      (Fintype.card ι).factorial * ((2*B)^Fintype.card ι * δ) := by
    simp [Fintype.card_perm]
  rw [← hv]
  refine Finset.sum_le_sum (fun σ _ => ?_)
  rw [← mul_sub, abs_mul, sign_abs, one_mul]
  simpa using product_change (fun i => A (σ i) i) (fun i => C (σ i) i) hB hδ
    (fun i => hf _ _) (fun i => hg _ _) (fun i => hd _ _) univ

end Singmaster.Cubic

