module

public import Coded.Values
public import Wide.Growing.Test

/-!
# The actual operator and the two decoded errors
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

abbrev tagged (H : Type) := fun i : Site => d.alphabet i × H

open scoped Classical
namespace Witness
variable {d} {p : ℕ} [Fact p.Prime] (w : d.Witness p)
open Rectangle (input output sectionMatrix)
open Arithmetic.Site (a u l r)

def maps (H : Type) [DecidableEq H] :
    d.Input p → Kernel (d.tagged H) (PacketAt (d.tagged H) (d.Output p)) (ZMod p) :=
  Screen.kernel (input d.bank) (output d.bank) (sectionMatrix d.bank p) w.Q
    (Classical.choice (Rectangle.probes_nonempty σ t m m'))

theorem local_maps (H : Type) [DecidableEq H] : LocalPair a Site.t (w.maps H) :=
  Screen.localPair _ _ _ _ _

variable {H : Type} [Fintype H] [DecidableEq H]

theorem target_eq :
    operate (w.maps H) (reduce p (pad H d.mainArr)) -
      pair (reduce p (pad H d.mainArr)) (reduce p (Stage.diag (d.Output p) {a,Site.t})) =
    Screen.errorOut (input d.bank) (output d.bank) w.Q (fun _ : H => id)
      (Prices.mainErrorWide d.bank centers p) := by
  let O := fun _ : H => Rectangle.lowFeaturesWide centers
  let Z := fun _ : H => Rectangle.mainMatricesWide d.bank centers
  have he : pad H d.mainArr = Screen.pile (input d.bank) (output d.bank) O Z := rfl
  rw [he]
  funext y
  unfold maps
  rw [Pi.sub_apply]
  have hx := Screen.on_pile (input d.bank) (output d.bank) (sectionMatrix d.bank p) w.Q
    (Classical.choice (Rectangle.probes_nonempty σ t m m')) O Z y
  have hy := Screen.pile_ideal (p := p) (input d.bank) (output d.bank) O Z y
  refine (congrArg₂ (· - ·) hx hy).trans ?_
  exact w.main_test (y a).1.1 (y u).1.1 (y l).1.1 (y Site.m).1.1 (y r).1.1 (y Site.t).1.1
    (y a).2 (y Site.t).2

theorem stack_eq (ν : H → Plan.Sample t) :
    operate (w.maps H) (reduce p (stack Site.m fun i => d.auxArr (ν i))) =
    Screen.errorOut (input d.bank) (output d.bank) w.Q Prod.mk
      (Prices.stackErrorWide d.bank centers p ν) := by
  let O := fun i => Rectangle.auxFeaturesWide centers (ν i)
  let Z := fun i => Rectangle.auxMatricesWide d.bank centers (ν i)
  have he : (stack Site.m fun i => d.auxArr (ν i)) =
      Screen.pile (input d.bank) (output d.bank) O Z := rfl
  rw [he]
  funext y
  unfold maps
  refine (Screen.on_pile (input d.bank) (output d.bank) (sectionMatrix d.bank p) w.Q
    (Classical.choice (Rectangle.probes_nonempty σ t m m')) O Z y).trans ?_
  exact w.stack_test ν (y Site.m).1.2
    (y a).1.1 (y u).1.1 (y l).1.1 (y Site.m).1.1 (y r).1.1 (y Site.t).1.1
    (y a).2 (y Site.t).2

end Witness
end Singmaster.Growing.Data
