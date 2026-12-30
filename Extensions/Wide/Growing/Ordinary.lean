module

public import Wide.Growing.Wires

/-!
# Ordinary rank bounds in the arithmetic comparison

The target retains all centers and a fixed fraction of the ordinary
orders. A single diagonal decomposition handles an arbitrary stack of
helpers at the tagged vertex.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Growing.Data

open Products (Plan Jet)
open Products.Plan.BankReady (Label)
open Rectangle (Tag BaseRow diagBox actual interpolation difference)
open Real Fintype

variable {t m m' : ℕ} {σ : Plan} {j g : ℕ} {τ W K : ℝ}
    {centers : σ.Family t m m'} (d : Data σ j g τ W K centers)

abbrev Tags (_ : Data σ j g τ W K centers) :=
  Tag (σ.labels m) (σ.labels m') (σ.jet t)

abbrev Retained (_ : Data σ j g τ W K centers) :=
  Tag (σ.labels m) (σ.labels m') (σ.jet t/4)

abbrev Diagonal (_ : Data σ j g τ W K centers) :=
  ↥(diagBox (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D)

theorem tags_pos : 0 < card d.Tags := by
  rw [← Nat.card_eq_fintype_card]
  exact Rectangle.tag_positive (Nat.succ_pos _) (Nat.succ_pos _) _

theorem retained_pos : 0 < card d.Retained := by
  rw [← Nat.card_eq_fintype_card]
  exact Rectangle.tag_positive (Nat.succ_pos _) (Nat.succ_pos _) _

theorem diagonal_pos : 0 < card d.Diagonal := by
  rw [Fintype.card_coe]
  exact Rectangle.diagBox_positive _ _ _ _ _ _ _

theorem retained_log : log (card d.Tags) - Prices.momentLoss ≤ log (card d.Retained) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, sub_le_iff_le_add]
  exact (Rectangle.tag_log_retained (Nat.succ_pos _) (Nat.succ_pos _) _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 16))
      (by norm_num : (0:ℝ) ≤ 4)) _)

theorem diagonal_log : log (card d.Diagonal) ≤ log (card d.Tags) + log σ.ratio := by
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, add_comm]
  exact Rectangle.diagBox_log centers.shape

theorem cell_nonempty : Nonempty (σ.SiteData d.bank.Wire t m m') := by
  obtain ⟨x,_⟩ := Rectangle.main_neWide d.bank centers
  exact ⟨x⟩

theorem readable (centers : σ.Family t m m') [Fintype (σ.Probes t m m')] :
    Nonempty (Rectangle.Readable
      (fun i j a b r e => (Rectangle.lowFeaturesWide centers i j a b r e : ℚ))
      (Jet (σ.jet t/4))) :=
  Rectangle.target_lower centers.center

theorem decomposition {H : Type} (ν : H → Plan.Sample t) :
    Nonempty (Rectangle.Decomposition
      (fun l : H × Label σ m m' => fun j a b r e =>
        (Rectangle.auxFeaturesWide centers (ν l.1) l.2 j a b r e : ℚ)) d.Diagonal) :=
  Rectangle.helper_upper centers.shape
    (fun l : H × Label σ m m' => (centers.auxiliary (ν l.1)).point l.2)

end Singmaster.Growing.Data
