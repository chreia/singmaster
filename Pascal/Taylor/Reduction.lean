module

public import Pascal.Taylor.Budget

/-!
# Integer cancellation from the moment bound

Only degree 4T is required. The integer mean value is used at order
(4T)^6 and lengths H no larger than the ambient scale P.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Taylor

open Singmaster.Numeric Singmaster.Vinogradov Finset Real

theorem of_mean_value {T : ℕ} {P : ℝ} (h : Scale T P)
    (hvm : ∀ H : ℕ, 0 < H → (H:ℝ) ≤ P →
      (J (4*T) ((4*T)^6) H : ℝ) ≤ 2^(1000*(4*T)^15) *
        (H:ℝ)^(2*((4*T:ℕ):ℝ)^6 - K (4*T) + 1/((4*T:ℕ):ℝ)^4)) :
    IntCancel T P := by
  intro Y a b j l u v hy hy' hu hv hj hl hjT hlT ha ha' hb
  obtain ⟨H,B,hs,hH,hb',hq⟩ := h.select hy hy' hj hl hjT hlT ha ha' hb
  obtain ⟨i,hi⟩ := hs.spaced (S := Icc u v) (by
    intro n hn
    obtain ⟨hle,hge⟩ := mem_Icc.mp hn
    exact ⟨hu.trans (Nat.cast_le.mpr hle), (Nat.cast_le.mpr hge).trans hv⟩)
  have hY : 1 ≤ Y := by linarith [hs.q4,hs.qle]
  have hv' := h.short_sum hs.hp hH hs.qle (count hY hv) hi (hvm H hs.hp hH)
  have hp := h.p
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
  exact hs.transfer (by positivity) hb' hq hv hu hv'

end Singmaster.Taylor
