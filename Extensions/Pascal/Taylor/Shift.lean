module

public import Pascal.Taylor.Error

/-!
# Returning to the original interval

Averaging over the H translates changes a sum of bounded terms by at
most 2H. The polynomial error and this boundary term use separate parts
of the target bound.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Finset Real

variable {T j l H u v : ℕ} {Y a b B Q Z : ℝ}

theorem shifted (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (u v h : ℕ) :
    ‖(∑ n ∈ Icc u v, f n) - ∑ n ∈ Icc u v, f (n+h)‖ ≤ 2 * h := by
  by_cases huv : u ≤ v
  · induction h with
    | zero => simp
    | succ h ih =>
      let g (n : ℕ) := f (n+h)
      have he : (∑ n ∈ Icc u v, f (n+(h+1))) - ∑ n ∈ Icc u v, f (n+h) =
          g (v+1) - g u := by
        rw [← sum_sub_distrib, ← sum_Icc_sub huv]
        exact sum_congr rfl fun n _ => by unfold g; rw [show n+(h+1) = n+1+h by omega]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ Icc u v, f (n+h)) _).trans ?_
      rw [norm_sub_rev (∑ n ∈ Icc u v, f (n+h)), he, Nat.cast_succ]
      have hg := (norm_sub_le (g (v+1)) (g u)).trans (add_le_add (hf _) (hf _))
      linarith
  · rw [Icc_eq_empty huv]
    simp only [sum_empty,sub_self,norm_zero]
    positivity

theorem average_shift (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (u v H : ℕ) :
    (H:ℝ) * ‖∑ n ∈ Icc u v, f n‖ ≤
      (∑ n ∈ Icc u v, ‖∑ h ∈ range H, f (n+h)‖) + H * (2*H) := by
  have he : ‖(H:ℂ) * (∑ n ∈ Icc u v, f n) -
      ∑ n ∈ Icc u v, ∑ h ∈ range H, f (n+h)‖ ≤ H*(2*H) := by
    have hz : (H:ℂ) * (∑ n ∈ Icc u v, f n) =
        ∑ _ ∈ range H, ∑ n ∈ Icc u v, f n := by rw [sum_const,nsmul_eq_mul,card_range]
    rw [sum_comm (s := Icc u v), hz, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    apply (sum_le_sum (g := fun _ => 2*(H:ℝ)) ?_).trans_eq
    · rw [sum_const,nsmul_eq_mul,card_range]
    · intro h hh
      exact (shifted _ hf _ _ _).trans (by gcongr; exact (mem_range.mp hh).le)
  have hb := sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans he)
  rw [norm_mul,Complex.norm_natCast] at hb
  exact hb.trans (add_le_add_left (norm_sum_le _ _) _)

theorem count (hY : 1 ≤ Y) (hv : (v:ℝ) ≤ 4*Y) : ((Icc u v).card:ℝ) ≤ 5*Y := by
  have hh : ((Icc u v).card:ℝ) ≤ v+1 := by
    rw [Nat.card_Icc]
    exact_mod_cast Nat.sub_le (v+1) u
  linarith

theorem Setup.transfer (h : Setup T j l H Y a b B Q) (hZ : 0 < Z) (hb : 8*Z ≤ B)
    (hq : 160*Z ≤ Q) (hv : (v:ℝ) ≤ 4*Y) (hu : Y/2 ≤ (u:ℝ))
    (hs : ∑ n ∈ Icc u v, ‖short H (coeffs T Y a b j l n)‖ ≤ Y * H / (2*Z)) :
    ‖∑ n ∈ Icc u v, eC (phase Y a b j l n)‖ ≤ Y/Z := by
  have hy := h.y
  have hy₁ : 1 ≤ Y := by linarith [h.q4,h.qle]
  have hp : 0 < (H:ℝ) := by exact_mod_cast h.hp
  have hq₀ := h.q
  have h₁ : (∑ n ∈ Icc u v, ‖∑ r ∈ range H, eC (phase Y a b j l (n+r))‖) ≤
      Y*H / (2*Z) + (5*Y)*(H*(8/Q)) := by
    calc
      _ ≤ ∑ n ∈ Icc u v, (‖short H (coeffs T Y a b j l n)‖ + H*(8/Q)) := by
        apply sum_le_sum
        intro n hn
        exact h.short_estimate (hu.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1))
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul]
        exact add_le_add hs (mul_le_mul_of_nonneg_right (count hy₁ hv) (by positivity))
  have h₂ : 5*Y*(H*(8/Q)) ≤ Y*H/(4*Z) := by field_simp; linarith
  have h₃ : H*(2*(H:ℝ)) ≤ Y*H/(4*Z) := by
    have h₃ := (mul_le_mul_of_nonneg_left hb hp.le).trans h.upper
    field_simp
    linarith
  apply le_of_mul_le_mul_left _ hp
  refine (average_shift (fun n => eC (phase Y a b j l n)) (by simp [norm_eC]) u v H).trans ?_
  calc
    _ ≤ Y*H/(2*Z) + Y*H/(4*Z) + Y*H/(4*Z) := add_le_add
      (h₁.trans (add_le_add_right h₂ _)) h₃
    _ = _ := by ring

end Singmaster.Taylor
