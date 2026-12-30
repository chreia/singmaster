module

public import Wide.Growing.Ordinary
public import Wide.Growing.Logarithms
public import Wide.Growing.PassTest

/-!
# Simultaneous tests over a single prime field

The two linear maps stay fixed as the helper stack varies.
The errors of both tests have explicit bounds on all three cuts.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Growing.Data

open Products (Plan bits)
open Decoder (Planned Coded)
open Rectangle (input output cellTest testError mainCellWide lowFeaturesWide mainMatricesWide
  auxFeaturesWide auxMatricesWide sectionMatrix outputMatrixWide)

variable {t m m' : ℕ} {σ : Plan} {j g : ℕ} {τ W K : ℝ}
    {centers : σ.Family t m m'} (d : Data σ j g τ W K centers)

structure Witness (d : Data σ j g τ W K centers) (p : ℕ) [Fact p.Prime] where
  Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m'
  valid : Coded centers Φ
  large : bits t ^ 3 ≤ p
  denominator : d.bank.denominator < p

theorem witness (B : ℕ) (r : ℝ) :
    ∃ p : ℕ, ∃ hp : p.Prime, B < p ∧ r < Real.log p ∧
      let _ : Fact p.Prime := ⟨hp⟩
      Nonempty (d.Witness p) := by
  obtain ⟨p,hp,hb,hr,Φ,hΦ⟩ := d.available.large
    (max B (max (bits t ^ 3) d.bank.denominator)) r
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨h₁,h₂,h₃⟩ := (max_lt_iff.trans (and_congr_right (fun _ => max_lt_iff))).mp hb
  exact ⟨p,hp,h₁,hr,⟨⟨Φ,hΦ,h₂.le,h₃⟩⟩⟩

namespace Witness

variable {d} {p : ℕ} [Fact p.Prime] (w : d.Witness p)

include w in
theorem main_cut : Prices.CutOracle d.bank p m m' (Prices.mainErrorWide d.bank centers p) :=
  d.tuned.main_cutWide centers d.bank w.large

include w in
theorem stack_cut {H : Type} [Fintype H] (ν : H → Plan.Sample t)
    (hH : Fintype.card H ≤ σ.m^2) :
    Prices.CutOracle d.bank p m m' (Prices.stackErrorWide d.bank centers p ν) :=
  d.tuned.stack_cutWide centers d.bank w.large ν hH

variable [Fintype (σ.Probes t m m')]

abbrev Q := outputMatrixWide d.bank centers w.Φ

theorem main_test (a u l b r v : σ.SiteData d.bank.Wire t m m') (i j' : d.Output p) :
    cellTest (input d.bank) (output d.bank) (sectionMatrix d.bank p) w.Q
        (lowFeaturesWide centers) (mainMatricesWide d.bank centers) a u l b r v i j' -
      (mainCellWide d.bank centers a u l b r v : ZMod p) * (if i = j' then 1 else 0) =
    testError (input d.bank) (output d.bank) w.Q (Prices.mainErrorWide d.bank centers p)
      (input d.bank ∘ a.1.1) (l.1.1,l.2.2.1.1) u.2.2.1.2
      (b.2.1.1,b.2.1.2,b.1.2) r.2.2.2.1 (output d.bank ∘ v.1.2,v.2.2.2.2) i j' := by
  rw [Rectangle.main_testWide d.bank centers w.valid, Rectangle.cellError_eq]

theorem stack_test {H : Type} (ν : H → Plan.Sample t) (η : H)
    (a u l b r v : σ.SiteData d.bank.Wire t m m') (i j' : d.Output p) :
    cellTest (input d.bank) (output d.bank) (sectionMatrix d.bank p) w.Q
      (auxFeaturesWide centers (ν η)) (auxMatricesWide d.bank centers (ν η))
      a u l b r v i j' =
    testError (input d.bank) (output d.bank) w.Q (Prices.stackErrorWide d.bank centers p ν)
      (input d.bank ∘ a.1.1) (l.1.1,l.2.2.1.1) u.2.2.1.2
      ((η,b.2.1.1),b.2.1.2,b.1.2) r.2.2.2.1 (output d.bank ∘ v.1.2,v.2.2.2.2) i j' := by
  rw [Rectangle.stack_testWide d.bank centers w.valid ν η, Rectangle.cellError_eq]
  rfl

end Witness
end Singmaster.Growing.Data
