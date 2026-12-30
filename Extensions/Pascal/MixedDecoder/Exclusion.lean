module

public import Pascal.MixedDecoder.Available
public import Wide.Growing.Exclusion

/-!
# A fixed polynomial upper bound on the column of a large displacement
-/

@[expose] public section

namespace Singmaster.MixedDecoder

open Products Growing Polarization
open Contact.Elimination (contactBudget)

def Parameters : Prop :=
  ∀ (C D e : ℕ), 0 < D → 0 < e →
    ∃ (g : ℕ) (τ : ℝ), 0 < τ ∧ τ ≤ 1 ∧
      ∀ (W K : ℝ), 0 ≤ W → ∃ (σ : Plan) (j : ℕ),
        σ.D = D ∧ σ.C = C ∧ σ.e = e ∧ σ.channelCost ≤ σ.Q ∧
        0+3 ≤ 2*σ.n ∧ 7*σ.a ≤ σ.r ∧ 6*σ.e ≤ σ.r ∧ Prices.Tuned σ j g τ W K

def Bound : Prop :=
  ∃ R A : ℕ, 0 < A ∧ ∀ ⦃a b x y : ℕ⦄, 0 < a → 0 < b → Directions.Shift a b x y →
    R ≤ a+b → x ≤ (a+b)^A

theorem exclusion (params : Parameters) (cert : Certificate) (ext : ExtensionBound) : Bound := by
  let D := 6*contactBudget+6
  let U := MixedPair.totalBudget contactBudget D
  let c := 4*U + 2*(D+382) + 8
  let C := 1000*(c+(D+382)+1)
  have hd : 0 < D+382 := Nat.add_pos_right _ (by decide : 0 < 382)
  obtain ⟨g,τ,hτ,hτ',choose⟩ := params C (D+382) (2*U+1) hd (Nat.succ_pos _)
  obtain ⟨W,K,hW,_,hex⟩ := cert (D+382) g τ hd hτ hτ'
  obtain ⟨σ,j,hD,hC,he,hq,hf,h₁,h₂,z⟩ := choose W K (zero_le_one.trans hW)
  have hc : 1000*(c+σ.D+1) ≤ σ.C := by rw [hD,hC]
  obtain ⟨A,hA,mom⟩ := input_signs hf
  let B := max (σ.bankThreshold j g) σ.expenseFloor
  let R := Displacement.threshold σ B
  let r := max (Displacement.powerFloor σ) (MixedGrid.exponent contactBudget)
  refine ⟨max R (200000000*contactBudget),r+1,Nat.succ_pos _,?_⟩
  intro a b x y ha hb h hM
  by_contra! hx
  have hpow : (a+b)^r < x :=
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans_lt hx
  obtain ⟨hr,hlarge⟩ := max_le_iff.mp hM
  obtain ⟨hB,s⟩ := Displacement.prepare_large h h₁ h₂ hr
    ((Nat.pow_le_pow_right (by omega) (le_max_left _ _)).trans hpow.le)
  let t := Displacement.W a b y
  have : Nonempty (Fin (4^σ.n)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  have pol : Witt.Extension A (bracket σ t c) (aperture σ t) := by
    apply ext hA mom (aperture_ge _ _ hc)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm _ 4]
    exact bracket_le s.ready hc
  have hL : 2*U ≤ σ.e := by rw [he]; exact Nat.le_succ _
  have had := available s ha hb hlarge
    ((Nat.pow_le_pow_right (by omega) (le_max_right _ _)).trans_lt hpow)
    hA le_rfl hD hL le_rfl hc hq pol
  obtain ⟨hbank,hcost⟩ := max_le_iff.mp hB
  exact hex (j := j) (centers := s.family hA) hD
    ⟨z,s.ready.bank z.degree z.gap hbank,hcost,had⟩

end Singmaster.MixedDecoder
