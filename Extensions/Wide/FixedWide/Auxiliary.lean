module

public import Wide.FixedWide.Target

/-!
# Ordinary helper bounds for a lifted family
-/

@[expose] public section

namespace Singmaster.FixedWide

open Products Majority

variable {t n m N k a b q v K D L u J C e x M : ℕ}

namespace Family

theorem lifted_radix (F : Family x t M k a)
    (hM : 0 < M) (hk : 0 < k) (he : 0 < e)
    (hq : 0 < q) (hcop : q.Coprime t) :
    ((F.lift hM hk hq hcop).numeral.radix + 1)^(k*a) ≤ helperBase (max M (k*a)) q e := by
  have h : F.numeral.radix % q + 1 ≤ max M (k*a) + q^2 + 1 := by
    have := Nat.mod_lt F.numeral.radix hq
    have := Nat.le_self_pow (by decide : 2 ≠ 0) q
    omega
  exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ he)))

theorem helper_coordinates (F : Family x t M k a)
    (hM : 0 < M) (hk : 0 < k) (ha : 0 < a) (he : 0 < e)
    (hq : 0 < q) (hcop : q.Coprime t) (i : Fin x × Fin 1) :
    CoordinateBound (weights4 M (k*a) e) (scale4 M (k*a) e) (helperBase (max M (k*a)) q e)
      (((F.lift hM hk hq hcop).ordinary ℕ).point i) := by
  obtain ⟨hx,hu⟩ := (F.first i.1).helper_bounds hM (le_max_left M (k*a)) hq hcop he
  have hN := (Nat.le_mul_of_pos_right k ha).trans (le_max_right M (k*a))
  have hv := (F.second.helper_bounds hk hN hq hcop he).2
  rw [← Nat.mul_one (scale4 M (k*a) e)]
  apply coordinateBound_four <;> rw [Nat.mul_one]
  · exact hx
  · exact F.lifted_radix hM hk he hq hcop
  · exact hu
  · exact hv

theorem lifted_small (F : Family x t M k a)
    (hM : 0 < M) (hk : 0 < k) (ha : 0 < a) (he : 0 < e)
    (hq : 0 < q) (hcop : q.Coprime t)
    (i : Fin x × Fin 1) (j : Fin 4) :
    (((F.lift hM hk hq hcop).ordinary ℤ).point i j).natAbs + 1 ≤
      helperBase (max M (k*a)) q e := by
  obtain ⟨hx,hu⟩ := (F.first i.1).helper_bounds hM (le_max_left M (k*a)) hq hcop he
  have hN := (Nat.le_mul_of_pos_right k ha).trans (le_max_right M (k*a))
  have hv := (F.second.helper_bounds hk hN hq hcop he).2
  rw [Family.ordinary_int, Int.natAbs_natCast]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact (Nat.le_self_pow hM.ne' _).trans hx
  · exact (Nat.le_self_pow (Nat.mul_pos hk ha).ne' _).trans (F.lifted_radix hM hk he hq hcop)
  · exact (Nat.le_self_pow he.ne' _).trans hu
  · exact (Nat.le_self_pow he.ne' _).trans hv

end Family

theorem ordinary_helper (h : Left t n m) (H : Left t N k)
    (hb : b ≤ m) (ha : 0 < a) (he : 0 < e) (hlo : bits t ≤ q) (hc : q.Coprime t)
    (budget : Budget L K u J C D) (hf : helperBase (max (m+b) (k*a)) q e ^ v ≤ t) :
    OrdinaryHelper ((target a h H hb).ordinary ℤ)
      (((target a h H hb).lift (by have := h.1.1; omega) H.1.1 ((Nat.succ_pos _).trans_le hlo) hc).ordinary ℤ)
      (m+b) (k*a) e L K u J C D v t q := by
  have hq : b < q := lt_of_lt_of_le (Nat.lt_succ_of_le (hb.trans h.index_le_log2)) hlo
  let F := target a h H hb
  have hM : 0 < m+b := by have := h.1.1; omega
  have hN := Nat.mul_pos H.1.1 ha
  have hx : b+1 ≤ m+b := by have := h.1.1; omega
  let Q := F.lift hM H.1.1 (by omega) hc
  exact ⟨fun i j => (Nat.pow_le_pow_left (F.lifted_small hM H.1.1 ha he (by omega) hc i j) _).trans hf,
    fun i j => F.lift_congruent hM H.1.1 (by omega) hc i (.inr j),
    Q.rankOver (lift_injective h hb hq hc) hx hN he budget,
    Q.helper_estimates hM hN he (helperBase_pos _ _ _)
      (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega)
      (F.helper_coordinates hM H.1.1 ha he (by omega) hc), hf⟩

end Singmaster.FixedWide
