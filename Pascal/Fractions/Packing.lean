module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Fractions in short intervals

The denominators of distinct fractions control their spacing.
Each fraction other than a fixed one uses the gap to its neighbor
on the side of the fixed fraction.
-/

@[expose] public section

namespace Singmaster.Fractions

open Finset

theorem reciprocal_gap {a b S : ℚ} (h : a < b) (hs : (b.den : ℚ) ≤ S) :
    1 / (a.den : ℚ) ≤ S * (b - a) := by
  have h1 : (1 : ℚ) ≤ (b-a).num := by
    exact_mod_cast Int.add_one_le_of_lt (Rat.num_pos.mpr (sub_pos.mpr h))
  have h2 : ((b-a).den : ℚ) ≤ (b.den : ℚ) * (a.den : ℚ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos b.den_pos a.den_pos) (Rat.sub_den_dvd b a)
  have ha : 0 < (a.den : ℚ) := by exact_mod_cast a.den_pos
  apply (div_le_iff₀ ha).mpr
  calc
    1 ≤ ((b-a).num : ℚ) := h1
    _ = ((b-a).den : ℚ) * (b-a) := (Rat.den_mul_eq_num _).symm
    _ ≤ (S * a.den) * (b-a) := mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_right hs ha.le)) (sub_nonneg.mpr h.le)
    _ = _ := by ring

theorem pack_below (F : Finset ℚ) {S L b : ℚ} (hb : (b.den : ℚ) ≤ S) (hL : L ≤ b)
    (h : ∀ a ∈ F, L ≤ a ∧ a < b ∧ (a.den : ℚ) ≤ S) :
    ∑ a ∈ F, 1 / (a.den : ℚ) ≤ S * (b - L) := by
  induction F using Finset.strongInductionOn generalizing b with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with hF|hF
    · rw [hF, sum_empty]
      have hs : 0 ≤ S := (Nat.cast_nonneg b.den).trans hb
      exact mul_nonneg hs (sub_nonneg.mpr hL)
    let a := F.max' hF
    have ha : a ∈ F := F.max'_mem hF
    obtain ⟨h1,h2,h3⟩ := h a ha
    have aux := ih (F.erase a) (erase_ssubset ha) h3 h1 (by
      intro x hx
      obtain ⟨hn, hx⟩ := mem_erase.mp hx
      exact ⟨(h x hx).1, lt_of_le_of_ne (F.le_max' x hx) hn, (h x hx).2.2⟩)
    rw [← sum_erase_add _ _ ha]
    exact (add_le_add aux (reciprocal_gap h2 hb)).trans_eq (by ring)

/-- All fractions except any one of them have a small sum of reciprocal denominators. -/
theorem pack_erase (F : Finset ℚ) {S L U b : ℚ} (hb : b ∈ F)
    (h : ∀ a ∈ F, L ≤ a ∧ a ≤ U ∧ (a.den : ℚ) ≤ S) :
    ∑ a ∈ F.erase b, 1 / (a.den : ℚ) ≤ S * (U - L) := by
  obtain ⟨hl,hu,hs⟩ := h b hb
  rw [← sum_filter_add_sum_filter_not (F.erase b) (fun a => a < b)]
  have left := pack_below ((F.erase b).filter (fun a => a < b)) hs hl (by
    intro a ha
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    have H := h a (mem_erase.mp ha).2
    exact ⟨H.1,ht,H.2.2⟩)
  let R := (F.erase b).filter (fun a => ¬ a < b)
  have hs' : ((-b).den : ℚ) ≤ S := by rwa [Rat.den_neg_eq_den]
  have right := pack_below (R.image Neg.neg) hs' (neg_le_neg hu) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact ⟨neg_le_neg (h a ha).2.1, neg_lt_neg (lt_of_le_of_ne (le_of_not_gt ht) hne.symm),
      by rw [Rat.den_neg_eq_den]; exact (h a ha).2.2⟩)
  rw [sum_image neg_injective.injOn] at right
  simp only [Rat.den_neg_eq_den] at right
  exact (add_le_add left right).trans_eq (by ring)

/-- In the interval for common prime ratios, either a denominator is
small or the combined lengths of all quotient intervals are small. -/
theorem pack_lengths (F : Finset ℚ) {m K : ℕ} {S L U : ℚ} (hK : 0 < K)
    (h : ∀ a ∈ F, L ≤ a ∧ a ≤ U ∧ (a.den : ℚ) ≤ S ∧
      K ≤ a.den ∧ a.den ≤ m)
    (hwidth : (K : ℚ) * (S * (U - L)) ≤ 7) :
    K * ∑ a ∈ F, (m / a.den + 1) ≤ 16 * m := by
  rcases F.eq_empty_or_nonempty with hF|⟨b,hb⟩
  · simp [hF]
  have hkq : 0 < (K : ℚ) := by exact_mod_cast hK
  have hsum := pack_erase F (S := S) (L := L) (U := U) hb (by
    intro a ha
    obtain ⟨h1,h2,h3,_⟩ := h a ha
    exact ⟨h1,h2,h3⟩)
  have h8 : (K : ℚ) * (∑ a ∈ F, 1 / (a.den : ℚ)) ≤ 8 := by
    rw [← sum_erase_add _ _ hb, mul_add]
    have h7 := (mul_le_mul_of_nonneg_left hsum hkq.le).trans hwidth
    have hbq : (K : ℚ) ≤ b.den := by exact_mod_cast (h b hb).2.2.2.1
    have h1 : (K : ℚ) * (1 / b.den) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (hkq.trans_le hbq), one_mul]
      exact hbq
    linarith
  have hm : ∀ a ∈ F, ((m / a.den + 1 : ℕ) : ℚ) ≤
      (2 * (m : ℚ)) * (1 / a.den) := by
    intro a ha
    have hd : 0 < (a.den : ℚ) := by exact_mod_cast a.den_pos
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hd]
    have hc : (m / a.den + 1) * a.den ≤ 2 * m := by
      rw [add_mul, one_mul, two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (h a ha).2.2.2.2
    exact_mod_cast hc
  have hh := Finset.sum_le_sum hm
  rw [← Finset.mul_sum] at hh
  have aux := mul_le_mul_of_nonneg_left h8
    (show (0 : ℚ) ≤ 2 * m by positivity)
  have hj : (K : ℚ) * (∑ a ∈ F, ((m / a.den + 1 : ℕ) : ℚ)) ≤ 16 * (m : ℚ) :=
    (mul_le_mul_of_nonneg_left hh hkq.le).trans (by rw [mul_left_comm]; linarith)
  exact_mod_cast hj

end Singmaster.Fractions
