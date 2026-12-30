module

public import Wide.FixedWide.Auxiliary
public import Wide.Polarization.Signs.Labels

/-!
# Height margin for signed input labels
-/

@[expose] public section

namespace Singmaster.FixedWide

open Products Polarization

variable {t n m N k a b q r s v e x M : ℕ}

theorem v_power_double (w : Window n m b r) (h : Left t n m)
    (hfar : (4*m)^(2*r) ≤ n) (i : Fin (b+1)) :
    ((targetRow h w.le i).v + 1)^(2*r) ≤ (n+(m+b))^(3*m) := by
  let X := n + (m+b)
  let v := (targetRow h w.le i).v
  have hm : 0 < m := h.1.1
  have hX : 0 < X := by unfold X; omega
  have hv : v ≤ X^b * m.factorial := targetRow_v_le h w.le i
  have hf : 2 * m.factorial ≤ (4*m)^m := by
    rw [Nat.mul_pow]
    have h₂ : 2 ≤ (4:ℕ)^m := by
      have := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ m from hm)
      omega
    exact Nat.mul_le_mul h₂ (Nat.factorial_le_pow _)
  have hu : v + 1 ≤ X^b * (4*m)^m := by
    have hp : 0 < v := (targetRow h w.le i).pos
    apply le_trans (show v+1 ≤ 2*v by omega)
    apply (Nat.mul_le_mul_left 2 hv).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hf
  apply (Nat.pow_le_pow_left hu _).trans
  rw [Nat.mul_pow, ← Nat.pow_mul, pow_right_comm (4*m), show 3*m = 2*m+m by omega, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hX (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ w.extra))
    (Nat.pow_le_pow_left (hfar.trans (Nat.le_add_right _ _)) _)


theorem v_margin (h : Left t n m) (w : Window n m b r)
    (hr : 2*s+1 ≤ r) (hs : 3 ≤ s)
    (hfar : (4*m)^(2*r) ≤ n) (i : Fin (b+1)) :
    ((targetRow h w.le i).v + 1)^(s+1) ≤ t := by
  have hv := v_power_double w h hfar i
  rw [Nat.pow_mul] at hv
  have hc : 3*m*(s+1) ≤ m*(r-1)*2 := by
    have hu : 3*(s+1) ≤ (r-1)*2 := by omega
    linarith only [Nat.mul_le_mul_left m hu]
  have hf := w.transfer h hv hc
  rw [pow_right_comm] at hf
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hf

theorem input_target (h : Left t n m) (H : Left t N k) (w : Window n m b r)
    (ha : 0 < a) (hs : 3 ≤ s) (hr : 2*s+1 ≤ r) (hk : s < k*a)
    (hfar : (4*m)^(2*r) ≤ n) (ht : targetFloor k a s e ≤ t)
    (i : Fin (b+1) × Fin 1) (j : Inputs a) :
    (((target a h H w.le).input i j).natAbs+1)^(s+1) ≤ t := by
  have ht' : 0 < t := h.1.2.2 ▸ Nat.choose_pos h.1.2.1.le
  have hroot := (Nat.pow_le_pow_right (Nat.succ_pos _) hk).trans (Numeral.root_le ht')
  rcases j with j | j
  · exact (Nat.pow_le_pow_left (Numeral.digit_small H ha ((max_le_iff.mp ht).1) j) _).trans
      ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans hroot)
  rw [Family.input_ordinary, Family.ordinary_int, Int.natAbs_natCast]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · have hu : r*(s+1) ≤ m*(r-1)*1 := by
      rw [Nat.mul_one]
      exact Nat.mul_le_mul w.long (by omega)
    exact (w.x_transfer h i.1 hu).trans (le_of_eq (pow_one t))
  · exact hroot
  · exact v_margin h w hr hs hfar i.1
  · exact (Nat.pow_le_pow_left (Nat.succ_le_succ (short_v_le H)) _).trans
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))).trans
        ((max_le_iff.mp ht).2))

theorem lifted_digit_base {y R : ℕ} (he : 0 < e) (hR : a+4 ≤ R) (hy : y ≤ R + q^2) :
    q+y+(a+1)*q^(a+1)+1 ≤ helperBase R q e := by
  let B := R + q^2 + 1
  have hq : q ≤ B := by unfold B; have := Nat.le_self_pow (by decide : 2 ≠ 0) q; omega
  have hp : B ≤ B^(a+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hb : 0 < B := Nat.succ_pos _
  have hy' : y+1 ≤ B := Nat.succ_le_succ hy
  have h₁ := Nat.mul_le_mul_left (a+1) (Nat.pow_le_pow_left hq (a+1))
  calc
    _ ≤ (a+4)*B^(a+1) := by linarith only [h₁,hq,hy',hp]
    _ ≤ B*B^(a+1) := Nat.mul_le_mul_right _ (by unfold B; omega)
    _ = B^(a+2) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hb ((show a+2 ≤ R by omega).trans (Nat.le_mul_of_pos_right _ he))

theorem Family.input_helper (F : Family x t M k a)
    (hM : 0 < M) (hk : 0 < k) (ha : 0 < a) (he : 0 < e)
    (hq : 0 < q) (hcop : q.Coprime t) (hR : a+4 ≤ M)
    (i : Fin x × Fin 1) (j : Inputs a) :
    (((F.lift hM hk hq hcop).input i j).natAbs+1) ≤ helperBase (max M (k*a)) q e := by
  rcases j with j | j
  · have hy := (F.second.lift_spec hk hq hcop).2.1
    have hN := (Nat.le_mul_of_pos_right k ha).trans (le_max_right M (k*a))
    exact (Nat.succ_le_succ (F.numeral.lift_digit_le hq _ j)).trans
      (lifted_digit_base he (hR.trans (le_max_left _ _)) (hy.trans (Nat.add_le_add_right hN _)))
  · exact F.lifted_small hM hk ha he hq hcop i j

end Singmaster.FixedWide
