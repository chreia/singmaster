module

public import Assembly.Accept

/-!
# Bounding the ideal test by the common comparison level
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

theorem compare (hw : W = Site.W (horizontal g) τ) (hk : 0 ≤ K) {J : Finset ℕ}
    (hJ : J ⊆ samplePrimes t) (hn : J.Nonempty) (hj : J.card ≤ σ.m^2)
    (hx : (geo).cost (marked σ.m Site.m (pad J d.mainArr)
      (Stage.stacked Site.m d.family J)) ≤
        σ.m * (geo).cost (Stage.stacked Site.m d.family J) + K) :
    (geo).cost (ideal σ.m readers (pad J d.mainArr) (Stage.stacked Site.m d.family J)) ≤
      d.scalar wOrd ((geo).cost (Stage.stacked Site.m d.family J)) + W*log 3 := by
  have hR : wOrd ≤ W := hw.symm ▸ Site.width_le (horizontal g) τ ordinary
  have hg : Flat.Vleft (geo).y ≤ W := hw.symm ▸ Site.stage_le C (horizontal g) τ
  have hW : 0 < W := hw.symm ▸ Site.W_pos (horizontal g) τ
  have hE := Screen.additive_nonneg (horizontal g) τ (d.overhead_nonneg J)
  refine Stage.test_positions (a := Site.a) (t := Site.t) (u := Site.m) (S := active)
    (by decide) (by decide) (by decide) d.reads_main.pad (d.reads_stack J)
    d.tuned.m_pos (d.stack_ne hJ hn) (d.pad_main_ne hn) hk hE hg hW hx ?_
  intro b r
  obtain ⟨p,hp,_,hr,⟨w⟩⟩ := d.witness 0 r
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,hr,d.Output p,d.Input p,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,w.maps J,w.accepts C hR b hJ hj hx⟩

include d C in
theorem contradiction (hw : W = Site.W (horizontal g) τ)
    (hk : K = Stage.charge W (Prices.xi σ.D)) (hk' : 0 ≤ K) : False := by
  have hw' : Flat.Vleft (geo).y ≤ W := hw.symm ▸ Site.stage_le C (horizontal g) τ
  have hW : 0 < W := hw.symm ▸ Site.W_pos (horizontal g) τ
  obtain ⟨J,hJ,hn,hj,hu,hx⟩ := d.exists_marked (geo) hw' hW
  rw [← hk] at hx
  have : Nonempty J := hn.to_subtype
  have hlo := (geo).cost_ideal (S := readers) (by exact ⟨Site.m,by decide⟩)
    d.tuned.m_pos (d.pad_main_ne hn) hu
  rw [Stage.cost_pad] at hlo
  have hg := (horizontal_pos g).le
  have hR : wOrd ≤ W := hw.symm ▸ Site.width_le (horizontal g) τ ordinary
  exact d.impossible (Site.width_ordinary hg d.tuned.calibration.ordinate.le)
    hR (Site.width_readers hg) (d.target_value C) hlo (d.compare C hw hk' hJ hn hj hx)

end Singmaster.Final.Data
