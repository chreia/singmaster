module

public import Pascal.Decoder.ChannelShift

/-!
# The channel equations for the two column families
-/

@[expose] public section

namespace Singmaster.Decoder

open Graph Majority MvPolynomial

variable {K ι X Y : Type} [Field K] [DecidableEq ι]
variable {p J d A : ℕ} [Fact p.Prime] [CharP K p]
variable {E : Type} [Fintype E] {v : E → Pool ι K}

omit [DecidableEq ι] in
theorem inChannels_contract (v : E → Pool ι K) (u : E → K) :
    inChannels (contract v u) = ∑ i, inChannels (v i) * C (u i) := by
  simp [contract]

omit [Fact p.Prime] [CharP K p] in
theorem contract_weighted (h : ∀ i j, Weighted (localWeight p j) d (v i))
    (u : E → K) (j : ι) : Weighted (localWeight p j) d (contract v u) := by
  let F := weightFiltration K (localWeight p j)
  exact F.sum fun i _ => F.times (h i j) (weighted_C _ _)

omit [Fact p.Prime] [CharP K p] in
theorem split_difference {f g : Pool ι K}
    (hf : ∀ j, Weighted (localWeight p j) d f) (hg : ∀ j, Weighted (localWeight p j) d g) :
    Packet.Split p d (inChannels (f - g)) :=
  inChannels_split fun j => (weightFiltration K (localWeight p j)).minus (hf j) (hg j)

/-- These two support statements are the input to the packet test. -/
structure Vanishes (A d : ℕ) (a : Fin 4 → W p K) (bad : Finset (Channel ι))
    (f : Pool ι K) : Prop where
  degree : Packet.Split p d (inChannels f)
  order : Packet.High p A (blockBad (failedBlocks bad))
    (Packet.shift (repeatedPoint ι a) (blockBad (failedBlocks bad)) (inChannels f))

variable {k m n e : ℕ} {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)] [DecidableEq X] [DecidableEq Y]
variable {g : Products.Grid X Y K} {a : Lift p m n g} {i : (X × Y) × Products.Jet J}
variable {V : RowIndex r₁ r₂ → Pool ι K} {bad : Finset (Channel ι)}

theorem Decodes.helper_channels (h : Decodes k J m n e d a i V)
    {X' Y' : Type} {z : Products.Grid X' Y' K} (b : Lift p m n z)
    (j : (X' × Y') × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p) :
    Vanishes A d (b.point j.1) bad
      (contract V (z.S₁ J r₁ r₂ j) - contract V (z.S₂ m e J r₁ r₂ j)) := by
  refine ⟨split_difference (contract_weighted h.bound _) (contract_weighted h.bound _),
    inChannels_vanish ?_ hA⟩
  rw [map_sub, h.helper b j _ ((failedBlocks_card _).trans hk), sub_self]

theorem Decodes.target_channels (h : Decodes k J m n e d a i V)
    (j : (X × Y) × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p) :
    Vanishes A d (a.point j.1) bad
      (contract V (g.S₁ J r₁ r₂ j) - if j = i then 1 else 0) ∧
    Vanishes A d (a.point j.1) bad
      (contract V (g.S₂ m e J r₁ r₂ j) - if j = i then 1 else 0) := by
  have aux (u : RowIndex r₁ r₂ → K)
      (he : wProbe (a.point j.1) J (failedBlocks bad) (contract V u) =
        if j = i then 1 else 0) :
      Vanishes A d (a.point j.1) bad (contract V u - if j = i then 1 else 0) := by
    refine ⟨split_difference (contract_weighted h.bound _) ?_, inChannels_vanish ?_ hA⟩
    · intro l
      let F := weightFiltration K (localWeight p l)
      split
      · exact F.mono F.one (Nat.zero_le _)
      · exact F.zero _
    · rw [map_sub, he]
      split <;> simp
  have ht := h.target j _ ((failedBlocks_card _).trans hk)
  exact ⟨aux _ ht.1, aux _ ht.2⟩

end Singmaster.Decoder
