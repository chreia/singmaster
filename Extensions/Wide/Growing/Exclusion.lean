module

public import Wide.Growing.Available
public import Wide.Growing.Selection
public import Wide.Growing.Data
public import Wide.Polarization.Signs.Labels

/-!
# Excluding collisions between one fixed and one growing sparse column

The length of the radix expansion is known before the number of channels
is fixed. The parameters governing heights of auxiliary centers are
chosen last.
-/

@[expose] public section

namespace Singmaster.Growing

open Products FixedWide Polarization
open Contact.Elimination (contactBudget)

def ExtensionBound : Prop :=
  ∀ {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    [Nonempty ι] [Nonempty β] {A : β → ι → ℤ} {d q : ℕ},
    Signs A → Linear.Moments A → 2 ≤ q → 100*d ≤ Fintype.card β*q → Witt.Extension A d q

theorem Certificate.fixed (cert : Certificate) (ext : ExtensionBound)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ M C : ℕ, ∀ ⦃t n N m : ℕ⦄, Left t n k → Left t N m → M ≤ m → m^C < N → False := by
  let D := max (6*contactBudget+6) k
  let c := blockCap k D
  let C := 1000*(c+(D+382)+1)
  have hd : 0 < D+382 := Nat.add_pos_right _ (by decide : 0 < 382)
  obtain ⟨g,τ,hτ,hτ',choose⟩ := Prices.selectWide k C hd (Decoder.ordinaryScale_pos D)
  obtain ⟨W,K,hW,_,hex⟩ := cert (D+382) g τ hd hτ hτ'
  obtain ⟨σ,j,hD,hC,he,hq,hf,z⟩ := choose W K (zero_le_one.trans hW)
  have hlarge : k ≤ σ.a := by
    have hl : k ≤ D := le_max_right _ _
    have := σ.target_degree
    omega
  have hc : 1000*(c+σ.D+1) ≤ σ.C := by rw [hD, hC]
  let a := FixedWide.length σ k
  obtain ⟨A,hA,mom⟩ := input_signs hf
  let B := max (σ.bankThreshold j g) σ.expenseFloor
  let R := FixedWide.threshold σ k a B
  refine ⟨max R (contactFloor k),R,?_⟩
  intro t n N m H h hm hn
  obtain ⟨hr,hfloor⟩ := max_le_iff.mp hm
  obtain ⟨hb,s⟩ := prepare_length h H.1.1 hlarge hr hn.le
  have : Nonempty (Fin (4^σ.n)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  have pol : Witt.Extension A (bracket σ t c) (aperture σ t) := by
    apply ext hA mom (aperture_ge _ _ hc)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm _ 4]
    exact bracket_le s.ready hc
  have ha := available s H hk (hfloor.trans (Nat.le_add_right _ _)) hA
    (le_max_left _ _) hD he.ge le_rfl hc hq pol
  obtain ⟨hbank,hcost⟩ := max_le_iff.mp hb
  exact hex (j := j) (centers := s.family H hA) hD
    ⟨z,s.ready.bank z.degree z.gap hbank,hcost,ha⟩

end Singmaster.Growing
