module

public import Schedule.Numerals
public import Schedule.Effective

@[expose] public section

namespace Singmaster.Numerals.Setup

open Products Final Decoder Effective Contact.Elimination Pair

variable {D B t I : ℕ} {W K : ℝ}

def cutoff (s : Setup) := nativeFloor s.make s.baseJ s.gap

theorem finite_bound (s : Setup) (hd : 6*contactBudget+6 ≤ D)
    (hD : s.D = D+382)
    (hC : 4*totalBudget contactBudget D + 2*s.D + 8 ≤ s.C)
    (he : 2*totalBudget contactBudget D ≤ s.e)
    (hW : 0 ≤ W) (hw : W ≤ s.x) (hk : K ≤ s.y)
    (hbad : Contradiction s.D s.gap (level s.d) W K)
    (hb : s.cutoff ≤ B)
    (interior : ((leftPairs t).filter fun p => p.1 ≤ p.2^B).card ≤ I) :
    (countedPairs t).ncard ≤ 2*(B+I+(B+1)^2) := by
  have hc : Compatible s.make D (totalBudget contactBudget D) := ⟨hD,hC,he⟩
  exact count_native hc hd (s.tune hW hw hk) hbad hb interior



def channel (D U : ℕ) := 4*U + 2*(D+382) + 8
def width (D U : ℕ) :=
  6 + 4 * 4^(Nat.clog 4 (40*(channel D U+(D+382)+1))+12)
def charge (D U : ℕ) :=
  2 * width D U + (2 + 10 * (D+382)) * (2 * width D U + 1)
def parameters (D U : ℕ) :=
  Setup.of (channel D U) (D+382) (2*U+1) (width D U) (charge D U)
    (Nat.succ_pos _) (Nat.succ_pos _)

theorem direct {U : ℕ} (hd : 6*contactBudget+6 ≤ D)
    (hu : totalBudget contactBudget D ≤ U)
    (hW : 0 ≤ W) (hw : W ≤ width D U) (hk : K ≤ charge D U)
    (hbad : Contradiction (D+382) (parameters D U).gap (level (parameters D U).d) W K)
    (hb : (parameters D U).cutoff ≤ B)
    (interior : ((leftPairs t).filter fun p => p.1 ≤ p.2^B).card ≤ I) :
    (countedPairs t).ncard ≤ 2*(B+I+(B+1)^2) := by
  have hc : 4*totalBudget contactBudget D + 2*(D+382) + 8 ≤ channel D U :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _) _
  have he : 2*totalBudget contactBudget D ≤ 2*U+1 :=
    (Nat.mul_le_mul_left _ hu).trans (Nat.le_succ _)
  exact (parameters D U).finite_bound hd rfl hc he hW hw hk hbad hb interior


end Singmaster.Numerals.Setup
