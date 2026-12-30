module

public import Pascal.Rectangle.Endpoints
public import Pascal.Cuts.Main

/-!
# Ordinary prices at the three error cuts
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products Real Fintype

variable {x y M N e L k u J C D c : ℕ}

/-- The price charged to the global ordinary spans and the local tags. -/
def price (x y J c : ℕ) := log c + log (Nat.card (Tag x y J))

theorem price_eq (h : OrdinaryShape x y M N e L k u J C D c) :
    exp (price x y J c) = (c:ℝ) * Nat.card (Tag x y J) := by
  have hcd := (diagBox_positive _ _ _ _ _ _ _).trans_le (diagBox_size h)
  have h₁ := Nat.pos_of_mul_pos_right hcd
  have h₂ := Nat.pos_of_mul_pos_left hcd
  rw [price, exp_add, exp_log (by positivity), exp_log (by positivity)]

theorem cut_price (h : OrdinaryShape x y M N e L k u J C D c) :
    (cutSize M N e L u C D : ℝ) ≤ exp (price x y J c) := by
  rw [price_eq h, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (cut_size h)

theorem tag_price (h : OrdinaryShape x y M N e L k u J C D c) :
    (card (Label x y) : ℝ) * card (Jet J) ≤ exp (price x y J c) := by
  have hc := Nat.pos_of_mul_pos_right
    ((diagBox_positive _ _ _ _ _ _ _).trans_le (diagBox_size h))
  rw [price_eq h, ← Nat.cast_mul, ← Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [← Fintype.card_prod, ← Nat.card_eq_fintype_card]
  exact Nat.le_mul_of_pos_left _ hc

theorem stack_price (ι : Type*) [Fintype ι] (h : OrdinaryShape x y M N e L k u J C D c)
    {W : ℝ} (hw : log (card ι) ≤ W) :
    (card (ι × Label x y) : ℝ) * card (Jet J) ≤ exp (price x y J c + W) := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_assoc, mul_comm (card ι : ℝ), exp_add]
  exact mul_le_mul (tag_price h) ((le_exp_log _).trans (exp_le_exp.mpr hw))
    (by positivity) (exp_pos _).le

theorem single_price (h : OrdinaryShape x y M N e L k u J C D c) {W : ℝ} (hw : 0 ≤ W) :
    (card (Label x y) : ℝ) * card (Jet J) ≤ exp (price x y J c + W) :=
  (tag_price h).trans (exp_le_exp.mpr (le_add_of_nonneg_right hw))

end Singmaster.Rectangle
