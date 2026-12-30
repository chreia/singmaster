module

public import Pascal.Rectangle.Tags
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dimensions of the ordinary diagonal and its readable subalphabet

Taking quotients and residues modulo four in every coordinate loses at
most four choices per coordinate, uniformly in the order cutoff.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products Real

def splitOrder (J : ℕ) (r : Jet J) : Jet (J/4) × (Fin 4 → Fin 4) :=
  (⟨Finsupp.equivFunOnFinite.symm (fun i => r.val i / 4), by
    have h := r.property
    rw [degree_four] at h ⊢
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    omega⟩, fun i => ⟨r.val i % 4, Nat.mod_lt _ (by decide)⟩)

theorem splitOrder_injective (J : ℕ) : Function.Injective (splitOrder J) := by
  intro r s h
  apply Subtype.ext
  ext i
  have h₁ := congrArg (fun p => p.1.val i) h
  have h₂ := congrArg (fun p => (p.2 i).val) h
  simp only [splitOrder, Finsupp.equivFunOnFinite_symm_apply_apply] at h₁ h₂
  omega

theorem jet_retained (J : ℕ) :
    Nat.card (Jet J) ≤ 4^4 * Nat.card (Jet (J/4)) := by
  have h := Nat.card_le_card_of_injective _ (splitOrder_injective J)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.mul_comm] at h
  exact h

theorem tag_retained (x y J : ℕ) :
    Nat.card (Tag x y J) ≤ 4^4 * Nat.card (Tag x y (J/4)) := by
  simp only [Tag, Nat.card_prod]
  rw [Nat.mul_left_comm (4^4)]
  exact Nat.mul_le_mul_left _ (jet_retained J)

theorem tag_positive {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (J : ℕ) :
    0 < Nat.card (Tag x y J) := by
  let : Nonempty (Tag x y J) := ⟨((⟨0,hx⟩,⟨0,hy⟩),zeroJet J)⟩
  exact Nat.card_pos

theorem tag_log_retained {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (J : ℕ) :
    log (Nat.card (Tag x y J)) ≤ log (Nat.card (Tag x y (J/4))) + 4 * log 4 := by
  have h := Real.log_le_log (Nat.cast_pos.mpr (tag_positive hx hy J))
    (Nat.cast_le (α := ℝ) |>.mpr (tag_retained x y J))
  have hp : 0 < (Nat.card (Tag x y (J/4)) : ℝ) := Nat.cast_pos.mpr (tag_positive hx hy _)
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) hp.ne', log_pow, add_comm] at h
  norm_num at h ⊢
  exact h

def degrees (M N e L u C D : ℕ) (i : Fin 4) :=
  sides M N e i * ((D+C+2)*(L*u))

def diagBox (M N e L u C D : ℕ) := Cuts.box fun i => 4 * degrees M N e L u C D i

variable {x y M N e L k u J C D c : ℕ}

theorem diagBox_size (h : OrdinaryShape x y M N e L k u J C D c) :
    (diagBox M N e L u C D).card ≤ c * Nat.card (Tag x y J) := by
  rw [diagBox, Cuts.box_card]
  simpa only [degrees, Nat.add_comm 1] using h.shape.2.2

theorem diagBox_positive (M N e L u C D : ℕ) : 0 < (diagBox M N e L u C D).card := by
  rw [diagBox, Cuts.box_card]
  exact Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem cut_size (h : OrdinaryShape x y M N e L k u J C D c) :
    (∏ i, (2 * degrees M N e L u C D i + 1)) ≤ c * Nat.card (Tag x y J) := by
  apply le_trans _ (diagBox_size h)
  rw [diagBox, Cuts.box_card]
  apply Finset.prod_le_prod
  intro i _
  omega

theorem diagBox_log {x y M N e L k u J C D c : ℕ}
    (h : OrdinaryShape x y M N e L k u J C D c) :
    log (diagBox M N e L u C D).card ≤ log c + log (Nat.card (Tag x y J)) := by
  have hp := diagBox_positive M N e L u C D
  have hcd := hp.trans_le (diagBox_size h)
  have h₁ := Nat.pos_of_mul_pos_right hcd
  have h₂ := Nat.pos_of_mul_pos_left hcd
  have hh := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le (α := ℝ) |>.mpr (diagBox_size h))
  rwa [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hh

end Singmaster.Rectangle

