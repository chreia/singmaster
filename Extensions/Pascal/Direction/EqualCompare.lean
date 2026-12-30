module

public import Pascal.Direction.EqualMeans

/-!
# Two products with the same number of factors

Scale the symmetric factors at S by T/S, and those at T by S/T.
The scales cancel in the product. The two lists now have the same
central value S T and can be compared with the list at R.
-/

@[expose] public section
noncomputable section
namespace Singmaster.Directions.Equal

open Finset Real

variable {k : ℕ} {S T R g a : ℝ}

def both (k : ℕ) := (range k).disjSum (range k)

def loss (k : ℕ) (S T : ℝ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun i => (T/S)*(dev k i)^2) (fun i => (S/T)*(dev k i)^2)

theorem both_card (k : ℕ) : (both k).card = 2*k := by
  simp [both, two_mul]

private theorem total_loss (k : ℕ) (S T : ℝ) :
    ∑ i ∈ both k, loss k S T i =
      (both k).card * (((k:ℝ)^2-1)/24*(T/S+S/T)) := by
  rw [both_card, both, sum_disjSum]
  simp only [loss,Sum.elim_inl,Sum.elim_inr,← mul_sum,dev_sum]
  push_cast
  ring

private theorem half_product (k : ℕ) (hs : 0 < S) (T : ℝ) :
    (∏ i ∈ range k, (S*T - (T/S)*(dev k i)^2)) =
      (T/S)^k * ∏ i ∈ range k, (S^2 - (dev k i)^2) := by
  calc
    _ = ∏ i ∈ range k, ((T/S)*(S^2 - (dev k i)^2)) := by
      apply prod_congr rfl
      intro i _
      field_simp
    _ = _ := by rw [prod_mul_distrib,prod_const,card_range]

private theorem both_product (k : ℕ) (hs : 0 < S) (ht : 0 < T) :
    (∏ i ∈ both k, (S*T-loss k S T i)) =
      (∏ i ∈ range k, (S^2 - (dev k i)^2)) *
      (∏ i ∈ range k, (T^2 - (dev k i)^2)) := by
  rw [both, prod_disjSum]
  simp only [loss,Sum.elim_inl,Sum.elim_inr]
  have he : (T/S)^k * (S/T)^k = 1 := by
    rw [← mul_pow,show T/S*(S/T)=1 by field_simp,one_pow]
  rw [half_product k hs T, mul_comm S T, half_product k ht S,
    mul_mul_mul_comm, he, one_mul]

private theorem scaled_loss {i : ℕ} (hi : i ∈ range k)
    (hs : 0 < S) (ht : 0 < T) (hg : 0 < g)
    (hc : g*((k:ℝ)^2/4) ≤ (g-1)*S^2) :
    0 ≤ (T/S)*(dev k i)^2 ∧ g*((T/S)*(dev k i)^2) ≤ (g-1)*(S*T) := by
  refine ⟨by positivity,?_⟩
  have he := (mul_le_mul_of_nonneg_left (dev_sq hi) hg.le).trans hc
  calc
    _ = (T/S)*(g*(dev k i)^2) := by ring
    _ ≤ (T/S)*((g-1)*S^2) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp

theorem compare_products (hk : 0 < k) (hr : 0 < R) (hs : 0 < S) (ht : 0 < T)
    (ha : 0 < a) (hg : 0 < g)
    (hcR : a*(k:ℝ)^2 ≤ (a-1)*R^2)
    (hcS : g*((k:ℝ)^2/4) ≤ (g-1)*S^2)
    (hcT : g*((k:ℝ)^2/4) ≤ (g-1)*T^2)
    (he : (∏ i ∈ range (2*k), (R^2 - (dev (2*k) i)^2)) =
      (∏ i ∈ range k, (S^2 - (dev k i)^2)) *
      (∏ i ∈ range k, (T^2 - (dev k i)^2))) :
    let A := (4*(k:ℝ)^2-1)/12
    let B := ((k:ℝ)^2-1)/24
    let W := T/S+S/T
    R^2-a*A ≤ S*T-B*W ∧ S*T-g*(B*W) ≤ R^2-A := by
  have hw : (range (2*k)).Nonempty := card_pos.mp (by rw [card_range]; omega)
  have h₁ : ∑ i ∈ range (2*k), (dev (2*k) i)^2 =
      ((range (2*k)).card:ℝ) * ((4*(k:ℝ)^2-1)/12) := by
    rw [dev_sum,card_range]
    push_cast
    ring
  have hm := mean_bounds (range (2*k)) (fun i => (dev (2*k) i)^2)
    (B := R^2) hw ha (by positivity) (by
      intro i hi
      refine ⟨sq_nonneg _, (mul_le_mul_of_nonneg_left (dev_sq hi) ha.le).trans ?_⟩
      push_cast
      linarith only [hcR]) h₁
  have hw' : (both k).Nonempty := card_pos.mp (by rw [both_card]; omega)
  have hn := mean_bounds (both k) (loss k S T) hw' hg (mul_pos hs ht) (by
    rintro (i|i) hi
    · exact scaled_loss (inl_mem_disjSum.mp hi) hs ht hg hcS
    · rw [mul_comm S T]
      exact scaled_loss (inr_mem_disjSum.mp hi) ht hs hg hcT) (total_loss k S T)
  rw [both_card,both_product k hs ht] at hn
  rw [card_range,he] at hm
  exact ⟨hm.1.trans hn.2,hn.1.trans hm.2⟩

end Singmaster.Directions.Equal
