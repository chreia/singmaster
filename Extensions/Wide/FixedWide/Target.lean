module

public import Wide.FixedWide.Estimates

/-!
# Bounds at the ordinary target
-/

@[expose] public section

namespace Singmaster.FixedWide

open Products Majority

variable {t n m N k a b r s K D L u J C e : ℕ}

def targetFloor (k a s e : ℕ) :=
  max (Numeral.digitFloor k a) ((k.factorial+1)^((e+1)*(s+1)))

theorem short_v_le (H : Left t N k) :
    (targetRow H (Nat.zero_le k) 0).v ≤ k.factorial := by
  simpa only [pow_zero, one_mul] using targetRow_v_le H (Nat.zero_le k) 0

theorem short_power (H : Left t N k) (ht : targetFloor k a s e ≤ t) :
    ((targetRow H (Nat.zero_le k) 0).v + 1)^(e*s) ≤ t ∧
    ((targetRow H (Nat.zero_le k) 0).v + 1)^s ≤ t := by
  have h := (Nat.pow_le_pow_left (Nat.succ_le_succ (short_v_le H)) _).trans
    ((max_le_iff.mp ht).2)
  constructor
  · exact (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mul_le_mul (Nat.le_succ e) (Nat.le_succ s))).trans h
  · exact (Nat.pow_le_pow_right (Nat.succ_pos _)
      ((Nat.le_succ s).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e)))).trans h

theorem target_coordinate (h : Left t n m) (H : Left t N k)
    (w : Window n m b r) (h₁ : 2*s+1 ≤ r) (h₂ : s ≤ k*a)
    (ht : targetFloor k a s e ≤ t)
    (i : Fin (b+1) × Fin 1) (j : Fin 4) :
    ((((target a h H w.le).ordinary ℤ).point i j).natAbs+1)^s ≤ t := by
  rw [Family.ordinary_int, Int.natAbs_natCast]
  obtain ⟨hx,hu⟩ := w.short_bounds h h₁ i.1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.le_mul_of_pos_left s (Nat.succ_pos b))).trans hx
  · have ht' : 0 < t := h.1.2.2 ▸ Nat.choose_pos h.1.2.1.le
    exact (Nat.pow_le_pow_right (Nat.succ_pos _) h₂).trans (Numeral.root_le ht')
  · exact hu
  · exact (short_power H ht).2

theorem ordinary_target (h : Left t n m) (H : Left t N k)
    (w : Window n m b r) (he : 0 < e)
    (h₁ : 2*s+1 ≤ r) (h₂ : 2*e+1 ≤ r) (h₃ : s ≤ k*a)
    (budget : Budget L K u J C D) (hs : 6*D ≤ s) (ht : targetFloor k a s e ≤ t) :
    OrdinaryTarget ((target a h H w.le).ordinary ℤ) (m+b) (k*a) e L K u J C D s t := by
  have ht' : 0 < t := h.1.2.2 ▸ Nat.choose_pos h.1.2.1.le
  have hM : b+1 ≤ m+b := by have := h.1.1; omega
  have hN : 0 < k*a := by have := budget.divisor; omega
  let F := target a h H w.le
  refine ⟨target_coordinate h H w h₁ h₃ ht, F.rankOver (targetRow_injective h w.le)
    hM hN he budget, F.target_estimates (by omega) hN he ht' budget hs ?_ ?_,
    F.second_nonzero _ _ _ _ _ _ _ _⟩
  · intro i
    obtain ⟨hx,hu⟩ := w.full_bounds h h₁ h₂ i.1
    have hy : (F.numeral.radix+1)^(k*a*s) ≤ t^(s+1) := by
      rw [Nat.pow_mul]
      exact (Nat.pow_le_pow_left (Numeral.root_le ht') _).trans
        (Nat.pow_le_pow_right ht' (Nat.le_succ s))
    have hv := (short_power H ht).1.trans (Nat.le_self_pow (Nat.succ_ne_zero s) t)
    exact coordinateBound_four hx hy hu hv
  · intro i
    obtain ⟨hx,hu⟩ := w.short_bounds h h₁ i.1
    rw [Fintype.card_fin, Fintype.card_fin]
    apply coordinateBound_four hx
    · rw [Nat.one_mul]
      exact (Nat.pow_le_pow_right (Nat.succ_pos _) h₃).trans (Numeral.root_le ht')
    · rw [Nat.one_mul]
      exact hu
    · rw [Nat.one_mul]
      exact (short_power H ht).2

end Singmaster.FixedWide
