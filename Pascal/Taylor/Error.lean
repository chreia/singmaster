module

public import Pascal.Taylor.Coefficient

/-!
# The error over a short shift

The polynomial has degree 4T. With the shift ratio B, the factor B^(4T)
in the denominator cancels two powers of the amplitude.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Finset Real

variable {T j l H n m : ℕ} {Y a b B Q : ℝ}

def coeffs (T : ℕ) (Y a b : ℝ) (j l : ℕ) (n : ℕ) (i : Fin (4*T)) :=
  alpha Y a b j l n (i.val+1)

theorem char_poly (T : ℕ) (Y a b : ℝ) (j l n u : ℕ) :
    eC (polyPhase (4*T) Y a b j l n u) =
      eC (phase Y a b j l n) * character (coeffs T Y a b j l n) (fun i => u^(i.val+1)) := by
  simp only [polyPhase,eC_add,character,coeffs,Nat.cast_pow]

theorem chord_diff (x y : ℝ) : ‖eC x - eC y‖ ≤ 8 * |x-y| := by
  have : eC x - eC y = (eC (x-y) - 1) * eC y := by
    rw [sub_mul,one_mul,← eC_add,sub_add_cancel]
  rw [this,norm_mul,norm_eC,mul_one]
  exact Fejer.chord_upper _

namespace Setup

variable (h : Setup T j l H Y a b B Q)
include h

theorem spaced {S : Finset ℕ}
    (hn : ∀ n ∈ S, Y/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 4*Y) :
    ∃ i, Spaced i H Y Q S (coeffs T Y a b j l) := by
  have := h.large
  refine ⟨⟨T-1,by omega⟩,?_⟩
  intro n hn' m hm' he
  simp only [coeffs, Nat.sub_add_cancel (show 1 ≤ T by omega)]
  exact h.difference (hn n hn').1 (hn n hn').2 (hn m hm').1 (hn m hm').2 he

theorem error {u : ℕ} (hu : u ∈ range H) (hn : Y/2 ≤ (n:ℝ)) :
    |phase Y a b j l (n+u) - polyPhase (4*T) Y a b j l n u| ≤ 1/Q := by
  have hy := h.y
  have hb := h.bp
  have hq := h.q
  have hn₀ : 0 < (n:ℝ) := by linarith
  have ht := h.large
  have hu' : (u:ℝ) ≤ H := by exact_mod_cast (mem_range.mp hu).le
  have hu₁ : (u:ℝ)/n ≤ 2/B := by
    rw [div_le_div_iff₀ hn₀ hb]
    exact ((mul_le_mul_of_nonneg_right hu' hb.le).trans h.upper).trans (by linarith)
  have hu₂ : ((u:ℝ)/n)^(4*T+1) ≤ (2/B)^(4*T) :=
    (pow_le_pow_left₀ (by positivity) hu₁ _).trans
      (pow_le_pow_of_le_one (by positivity) ((div_le_one hb).mpr h.bbig) (by omega))
  have hn₁ : |Y/n| ≤ 2 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hn₀]
    linarith
  have hc (r : ℕ) (hr : r ≤ T) (x : ℝ) (hx : |x| ≤ |a|) :
      |x| * |Y/n|^r * 2^(r+(4*T+1)) ≤ |a| * 2^(7*T) := by
    rw [mul_assoc]
    apply mul_le_mul hx _ (by positivity) (by positivity)
    calc
      |Y/n|^r * 2^(r+(4*T+1)) ≤ 2^r * 2^(r+(4*T+1)) := by gcongr
      _ ≤ 2^(7*T) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hq₁ : 1 ≤ Q := by linarith [h.q4]
  have ha₀ : 0 < |a| := lt_of_lt_of_le (by positivity) h.major
  have hag : |a| * Q^2 ≤ B^(4*T) := by
    calc
      _ ≤ |a| * |a| := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hq₁ (show 2 ≤ 100 by decide)).trans h.major) ha₀.le
      _ = _ := by rw [← h.amp,← pow_add,show 2*T+2*T=4*T by omega]
  apply (diff hy hn₀ (4*T) a b j l u).trans
  apply (mul_le_mul (add_le_add (hc j h.jle a le_rfl) (hc l h.lle b h.ab))
    hu₂ (by positivity) (by positivity)).trans
  calc
    _ = |a| * 2^(7*T+1+4*T) / B^(4*T) := by rw [div_pow,pow_add,pow_succ]; ring
    _ ≤ |a| * Q / B^(4*T) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ ha₀.le
      exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans h.qbig
    _ ≤ 1/Q := by rw [div_le_div_iff₀ (by positivity) hq,one_mul,mul_assoc,← sq]; exact hag

theorem short_estimate (hn : Y/2 ≤ (n:ℝ)) :
    ‖∑ u ∈ range H, eC (phase Y a b j l (n+u))‖ ≤
      ‖short H (coeffs T Y a b j l n)‖ + H * (8/Q) := by
  have hd : ‖∑ u ∈ range H, eC (phase Y a b j l (n+u)) -
      ∑ u ∈ range H, eC (polyPhase (4*T) Y a b j l n u)‖ ≤ H * (8/Q) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => 8/Q) fun u hu => ?_).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul])
    apply (chord_diff _ _).trans
    rw [div_eq_mul_one_div 8]
    exact mul_le_mul_of_nonneg_left (h.error hu hn) (by norm_num)
  apply (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hd)).trans
  simp only [char_poly, ← mul_sum, norm_mul,norm_eC,one_mul,short,le_refl]

end Setup

end Singmaster.Taylor
