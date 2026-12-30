module

public import Pascal.MixedDecoder.Witness
public import Pascal.MixedPair.Main

/-!
# Units on the displacement window
-/

@[expose] public section
namespace Singmaster.MixedDecoder

open Products FixedWide Growing
open Contact.Elimination (contactBudget)
open Displacement (target W)

variable {σ : Plan} {a b x y e D C₀ p : ℕ} [Fact p.Prime]

theorem window (ha : 0 < a) (hb : 0 < b) (h : Directions.Shift a b x y)
    (he : e ≤ a+b) (hlarge : 200000000*contactBudget ≤ a+b)
    (hx : (a+b)^(MixedGrid.exponent contactBudget) < x)
    (hp : MixedGrid.threshold contactBudget (a+b+3*e) x y < p)
    (hD : 6*contactBudget+6 ≤ D) (hd : σ.D = D+382)
    (hL : 2*MixedPair.totalBudget contactBudget D ≤ σ.e)
    (hc : 4*MixedPair.totalBudget contactBudget D + 2*(D+382) + 8 ≤ C₀) :
    Units σ (W a b y) (a+b+3*e) (a+e) (b+2*e) (b+e) C₀ p (target a b x y e) := by
  have hs : Decoder.Slack (time σ (W a b y)) (joint σ (W a b y)) D
      (MixedPair.totalBudget contactBudget D) C₀ σ.e :=
    ⟨hL,hc,time_pos σ _,joint_le_time σ _⟩
  obtain ⟨f,g,hfg,hf⟩ := MixedPair.exists_window ha hb h he hlarge hx hp hD
  intro i
  rw [hd]
  exact normalize (by omega) hs hfg (MixedGeometry.target_center_all h i) (hf i)

end Singmaster.MixedDecoder
