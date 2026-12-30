module

public import Pascal.Final.Ordinary
public import Pascal.Final.Logarithms
public import Pascal.Rectangle.PassTest

/-!
# Simultaneous tests over a single prime field

The two linear maps stay fixed as the helper stack varies.
The errors of both tests have explicit bounds on all three cuts.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Final.Data

open Products (Plan bits)
open Decoder (Planned PlannedBundle)
open Rectangle (input output cellTest testError mainCell lowFeatures mainMatrices
  auxFeatures auxMatrices sectionMatrix outputMatrix)

variable {t n m n' m' : ℕ} {σ : Plan} {j g : ℕ} {τ W K : ℝ}
    {h : Left t n m} {h' : Left t n' m'} (d : Data σ j g τ W K h h')

structure Witness (d : Data σ j g τ W K h h') (p : ℕ) [Fact p.Prime] where
  Φ : Planned σ (Fin σ.blocks) (ZMod p) p t m m'
  valid : PlannedBundle σ h h' Φ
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
theorem main_cut : Prices.CutOracle d.bank p m m' (Prices.mainError d.bank p h h') :=
  d.tuned.main_cut d.prepared d.bank w.large

include w in
theorem stack_cut {H : Type} [Fintype H] (ν : H → Plan.Sample t)
    (hH : Fintype.card H ≤ σ.m^2) :
    Prices.CutOracle d.bank p m m' (Prices.stackError d.bank d.prepared p ν) :=
  d.tuned.stack_cut d.prepared d.bank w.large ν hH

variable [Fintype (σ.Probes t m m')]

abbrev Q := outputMatrix d.bank h h' w.Φ

theorem main_test (a u l b r v : σ.SiteData d.bank.Wire t m m') (i j' : d.Output p) :
    cellTest (input d.bank) (output d.bank) (sectionMatrix d.bank p) w.Q
        (lowFeatures σ h h') (mainMatrices d.bank h h') a u l b r v i j' -
      (mainCell d.bank h h' a u l b r v : ZMod p) * (if i = j' then 1 else 0) =
    testError (input d.bank) (output d.bank) w.Q (Prices.mainError d.bank p h h')
      (input d.bank ∘ a.1.1) (l.1.1,l.2.2.1.1) u.2.2.1.2
      (b.2.1.1,b.2.1.2,b.1.2) r.2.2.2.1 (output d.bank ∘ v.1.2,v.2.2.2.2) i j' := by
  rw [Rectangle.main_test d.bank w.valid, Rectangle.cellError_eq]
  rfl

theorem stack_test {H : Type} (ν : H → Plan.Sample t) (η : H)
    (a u l b r v : σ.SiteData d.bank.Wire t m m') (i j' : d.Output p) :
    cellTest (input d.bank) (output d.bank) (sectionMatrix d.bank p) w.Q
      (auxFeatures d.prepared (ν η)) (auxMatrices d.bank d.prepared (ν η))
      a u l b r v i j' =
    testError (input d.bank) (output d.bank) w.Q (Prices.stackError d.bank d.prepared p ν)
      (input d.bank ∘ a.1.1) (l.1.1,l.2.2.1.1) u.2.2.1.2
      ((η,b.2.1.1),b.2.1.2,b.1.2) r.2.2.2.1 (output d.bank ∘ v.1.2,v.2.2.2.2) i j' := by
  rw [Rectangle.stack_test d.bank d.prepared w.valid ν η, Rectangle.cellError_eq]
  rfl

end Witness
end Singmaster.Final.Data
