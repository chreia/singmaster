module

public import Assembly.Identities
public import Pascal.Final.Scalar

/-!
# A common allowance for the decoded errors
-/

@[expose] public section
open ArithmeticProofFramework Real Fintype
noncomputable section
namespace Singmaster.Final.Data
open Arithmetic
open Products (Plan samplePrimes bits)
open Products.Plan.BankReady (Label Channels)
open Prices (horizontal horizontal_pos)
open Arithmetic.Site (stage width ordinary active readers)

variable {σ : Plan} {t n n' m m' j g : ℕ} {τ W K : ℝ}
    {h : Left t n m} {h' : Left t n' m'} (d : Data σ j g τ W K h h')
    (C : LiouvilleFlatCertificate) [Fintype (σ.Probes t m m')]

local notation "geo" => stage C (horizontal g) τ
local notation "wOrd" => width (horizontal g) τ ordinary
local notation "wAct" => width (horizontal g) τ active

abbrev Row (_ : Data σ j g τ W K h h') :=
  Rectangle.BaseRow (σ.labels m) (σ.labels m') (σ.jet t)

def localSize (Γ : Type) [Fintype Γ] : ℝ :=
  max 0 (max (log (card (d.bank.Wire × d.Row))) (max
    (log (card (Cuts.Middle Γ (Products.Jet (σ.jet t)) d.bank.Wire))) (log (card d.Row))))

def overhead (H : Type) [Fintype H] :=
  max (d.localSize (Label σ m m')) (d.localSize (H × Label σ m m'))

omit [Fintype (σ.Probes t m m')] in
theorem localSize_nonneg (Γ : Type) [Fintype Γ] : 0 ≤ d.localSize Γ :=
  le_max_left _ _

omit [Fintype (σ.Probes t m m')] in
theorem overhead_nonneg (H : Type) [Fintype H] : 0 ≤ d.overhead H :=
  (d.localSize_nonneg _).trans (le_max_left _ _)

open scoped Classical

namespace Witness
variable {d} {p : ℕ} [Fact p.Prime] (w : d.Witness p)
open Rectangle (input output sectionMatrix)
open Arithmetic.Site (a u l r)

variable {H Γ : Type} [Fintype H] [Fintype Γ]

theorem short (hw : wOrd ≤ W) (u₀ : ℝ)
    (rd : H → Label σ m m' → Γ)
    (T : Rectangle.ErrorArray (Channels σ) d.bank.grid.pass.Index d.bank.grid.pass.Index
      Γ (Products.Jet (σ.jet t)) d.Row (σ.Probes t m m') (d.Output p) (d.Input p) (ZMod p))
    (hu : d.localSize Γ ≤ d.overhead H)
    (hc : Prices.CutOracle d.bank p m m' T)
    (b : ℕ) :
    (geo).Short (X := PacketAt (d.tagged H) (d.Output p)) (2^b)
      (Screen.errorOut (input d.bank) (output d.bank) w.Q rd T)
      (d.errorCap wOrd wAct u₀ p)
      (Screen.additive (horizontal g) τ (d.overhead H) * (1+b)) := by
  have hp : Nonempty (σ.Probes t m m') := Rectangle.probes_nonempty _ _ _ _
  have hg := (horizontal_pos g).le
  have ht := d.tuned.calibration.ordinate.le
  obtain ⟨h₀,hl,hm,hr⟩ := (max_le_iff.mp hu).imp_right
    (fun h' => (max_le_iff.mp h').imp_right max_le_iff.mp)
  refine Screen.short_of_cuts (E := σ.Probes t m m') (B := d.Output p)
    (D := d.Input p) (σ := Channels σ) C (input d.bank) (output d.bank)
    w.Q rd T hg ht h₀ hl hm hr ?_
  intro hT
  obtain ⟨b,c,e,hr,hz⟩ := hc hT
  exact ⟨b,c,e,hr,hz.1,hz.2.1,hz.2.2.1,d.error u₀ (Site.width_ordinary hg ht) hw
    (Site.width_active hg ht) hz⟩

end Witness
end Singmaster.Final.Data
