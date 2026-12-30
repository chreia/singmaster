module

public import Schedule.GeometricRoute
public import Schedule.NaturalCeiling
public import Pascal.Numeric.Main

/-!
# The numerical comparison and a closed multiplicity bound

The natural parameters are selected by arithmetic before the two real
costs are constructed. The only geometric input is a bound for the width
by half the length of a closed tour, plus one.
-/

@[expose] public section
namespace Singmaster.Numerals.Setup

open Products Final Prices Contact.Elimination Pair

/-- The two comparison charges at precisions one half and one over ten D. -/
noncomputable def compareCost (D : ℕ) (W : ℝ) : ℝ :=
  2*W + (W * Real.log 4 + 1) / (1/2) + (W * Real.log 4 + 1) / xi D

theorem width_bound {D U : ℕ} {W : ℝ}
    (hw : W ≤ 6 + 2 * horizontal (parameters D U).gap) :
    W ≤ (width D U : ℝ) := by
  have he : width D U = 6 + 4 * 4^(parameters D U).gap := rfl
  apply hw.trans_eq
  rw [he, horizontal, factor]
  push_cast
  ring

theorem charge_bound {D U : ℕ} {W : ℝ} (hW : 0 ≤ W) (hw : W ≤ (width D U : ℝ)) :
    compareCost (D+382) W ≤ (charge D U : ℝ) := by
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h : W * Real.log 4 + 1 ≤ 2 * (width D U : ℝ) + 1 := by
    linarith only [hw, mul_le_mul_of_nonneg_left h4 hW]
  calc
    _ = 2*W + (2 + 10 * ((D+382 : ℕ):ℝ)) * (W * Real.log 4 + 1) := by
      unfold compareCost xi
      simp only [one_div, div_inv_eq_mul]
      ring
    _ ≤ 2 * (width D U : ℝ) +
        (2 + 10 * ((D+382 : ℕ):ℝ)) * (2 * (width D U : ℝ)+1) :=
      add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num))
        (mul_le_mul_of_nonneg_left h (by positivity))
    _ = _ := by unfold charge; push_cast; rfl

/-- A geometric estimate with the width and charge retained explicitly. -/
def WidthCertificate : Prop :=
  ∀ (D g : ℕ) (τ : ℝ), 0 < D → 0 < τ → τ ≤ 1 →
    ∃ W : ℝ, 0 ≤ W ∧ W ≤ 6 + 2 * horizontal g ∧
      Contradiction D g τ W (compareCost D W)

theorem schedule (hc : WidthCertificate) (D U : ℕ) :
    ∃ W K : ℝ, 0 ≤ W ∧ W ≤ (width D U : ℝ) ∧ K ≤ (charge D U : ℝ) ∧
      Contradiction (D+382) (parameters D U).gap (level (parameters D U).d) W K := by
  have ht := calibrate_at (parameters D U).d
  obtain ⟨W,hW,hw,hbad⟩ :=
    hc (D+382) (parameters D U).gap _ (Nat.succ_pos _) ht.ordinate ht.small
  have hwidth := width_bound hw
  exact ⟨W,_,hW,hwidth,charge_bound hW hwidth,hbad⟩

/-- The first admissible contact degree, with its exact budget. -/
def firstD : ℕ := 6 * contactBudget + 6
def firstU : ℕ := totalBudget contactBudget firstD

/-- A common power for the sparse and interior estimates. -/
def upperBound (D U : ℕ) : ℕ := (arithmetic D U).cutoff + 1

theorem positive (D U : ℕ) : 0 < upperBound D U := Nat.succ_pos _

theorem cutoff_le (D U : ℕ) : (parameters D U).cutoff ≤ upperBound D U := by
  rw [upperBound, arithmetic_eq]
  exact Nat.le_succ _

def exponent : ℕ := upperBound firstD firstU

theorem exponent_pos : 0 < exponent := positive firstD firstU

/-- The final numerical bound for the full triangle. -/
def capOf (B : ℕ) : ℕ := 2*(B+(2^(2^(5000000*B))+2)+(B+1)^2)
def cap : ℕ := capOf exponent

theorem bounded_at {D U B t : ℕ} (hd : 6*contactBudget+6 ≤ D)
    (hu : totalBudget contactBudget D ≤ U) (hb : (parameters D U).cutoff ≤ B)
    (hB : 0 < B) (hc : WidthCertificate) : (countedPairs t).ncard ≤ capOf B := by
  obtain ⟨W,K,hW,hw,hk,hbad⟩ := schedule hc D U
  exact direct hd hu hW hw hk hbad hb (Numeric.finite_interior hB t)

theorem bounded (hc : WidthCertificate) (t : ℕ) : (countedPairs t).ncard ≤ cap :=
  bounded_at (D := firstD) (U := firstU) (B := exponent) (t := t)
    le_rfl le_rfl (cutoff_le firstD firstU) exponent_pos hc

end Singmaster.Numerals.Setup
