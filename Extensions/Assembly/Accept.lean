module

public import Assembly.Allowance

/-!
# Testing the selected word at a certificate prime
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

open scoped Classical
namespace Witness
variable {d} {p : ℕ} [Fact p.Prime] (w : d.Witness p)
open Rectangle (input output sectionMatrix)
open Arithmetic.Site (a u l r)

theorem accepts (hw : wOrd ≤ W) (b : ℕ) {J : Finset ℕ}
    (hJ : J ⊆ samplePrimes t) (hj : J.card ≤ σ.m^2)
    (hx : (geo).cost (marked σ.m Site.m (pad J d.mainArr)
      (Stage.stacked Site.m d.family J)) ≤
        σ.m * (geo).cost (Stage.stacked Site.m d.family J) + K) :
    (geo).Tested (pad J d.mainArr) (Stage.stacked Site.m d.family J)
      σ.m a Site.t Site.m active K
      (d.scalar wOrd ((geo).cost (Stage.stacked Site.m d.family J)))
      (Screen.additive (horizontal g) τ (d.overhead J)) b p (w.maps J) := by
  let u₀ := (geo).cost (Stage.stacked Site.m d.family J)
  have hg := (horizontal_pos g).le
  have hR := Site.width_ordinary hg d.tuned.calibration.ordinate.le
  refine ⟨w.local_maps J, ?_, d.errorCap wOrd wAct u₀ p, ?_, ?_, ?_⟩
  · simp only [Stage.leg,stage,Site.at_dist hg]
    exact d.actual p hR hw (d.helper_value C hJ) hx
  · simp only [Stage.leg,stage,Site.at_dist hg]
    exact d.errorCap_add wOrd wAct u₀ p
  · rw [w.target_eq]
    exact w.short C hw u₀ (H := J) (fun _ => id)
      (Prices.mainError d.bank p h h') (le_max_left _ _) w.main_cut b
  · rw [d.stack_aux hJ]
    let ν : J → Plan.Sample t := fun i => ⟨i.val,hJ i.property⟩
    rw [w.stack_eq ν]
    exact w.short C hw u₀ Prod.mk (Prices.stackError d.bank d.prepared p ν)
      (le_max_right _ _) (w.stack_cut ν ((card_coe J).le.trans hj)) b

end Witness
end Singmaster.Final.Data
