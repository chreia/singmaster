module

public import Coded.Base

/-!
# The values of the target and helper stack
-/

@[expose] public section
open ArithmeticProofFramework Real Fintype
noncomputable section
namespace Singmaster.Growing.Data
open Arithmetic
open Products (Plan samplePrimes bits)
open Products.Plan.BankReady (Label Channels)
open Prices (horizontal horizontal_pos)
open Arithmetic.Site (stage width ordinary active readers)

variable {σ : Plan} {t m m' j g : ℕ} {τ W K : ℝ}
    {centers : σ.Family t m m'} (d : Data σ j g τ W K centers)
    (C : LiouvilleFlatCertificate) [Fintype (σ.Probes t m m')]

local notation "geo" => stage C (horizontal g) τ
local notation "wOrd" => width (horizontal g) τ ordinary
local notation "wAct" => width (horizontal g) τ active

theorem target_value :
    2*d.flatMask - d.maskPrice + wOrd*log (card d.Retained) ≤ (geo).cost d.mainArr := by
  have : Nonempty d.bank.Wire := d.wire_nonempty
  have : Nonempty d.Retained := Fintype.card_pos_iff.mp d.retained_pos
  obtain ⟨q⟩ := readable centers
  obtain ⟨x⟩ := d.cell_nonempty
  exact Site.letter_lower C (horizontal_pos g).le τ x d.inEquiv d.outEquiv
    (Rectangle.lowFeaturesWide centers) (d.bank.mainNumWide centers) (H := d.Retained) Prod.fst
    (f := q.left) (g := q.lower) (h := q.right) (k := q.probe) (q := q.middle)
    q.formula d.mainInverse

theorem stacked_value {H : Type} [Fintype H] (ν : H → Plan.Sample t) :
    (geo).cost (stack Site.m (fun i => d.auxArr (ν i))) ≤
      d.maskPrice + wOrd * log (card d.Diagonal) := by
  have : Nonempty d.bank.Wire := d.wire_nonempty
  have : Nonempty d.Diagonal := Fintype.card_pos_iff.mp d.diagonal_pos
  obtain ⟨q⟩ := d.decomposition ν
  let O := fun i : H × Label σ m m' => Rectangle.auxFeaturesWide centers (ν i.1) i.2
  let T := fun i : H × Label σ m m' => d.bank.auxNumWide centers (ν i.1) i.2
  have he := (geo).letter_upper (Rectangle.readIn d.bank) (Rectangle.readOut d.bank)
    O T q.left q.lower q.right q.probe q.middle q.formula
  let f (i : Site) (x : d.alphabet i × H) :=
    Rectangle.labelBy (fun l => (x.2,l)) x.1
  have hf := (geo).cost_select (Y := fun i => d.alphabet i × H) f
    (letter (Rectangle.readIn d.bank) (Rectangle.readOut d.bank) O T)
  apply hf.trans
  simp only [stage,Site.al,Site.lm,Site.mt,one_mul] at he
  exact he

theorem helper_value {J : Finset ℕ} (hJ : J ⊆ samplePrimes t) :
    (geo).cost (Stage.stacked Site.m d.family J) ≤
      d.maskPrice + wOrd * log (card d.Diagonal) := by
  rw [d.stack_aux hJ]
  exact d.stacked_value C (Rectangle.sampleSubset hJ)

end Singmaster.Growing.Data
