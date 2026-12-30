module

public import Pascal.Transport.Junction

/-!
# Repairing an entire permutation layer
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {J ν d a m q H E : ℕ} {L : Line J ν d}
  {A A' : α → Mask} {B B' : β → Mask}

def repairEdge (L : Line J ν d) (m q : ℕ) (σ : α ≃ β) (A' : α → Mask) (B' : β → Mask) :
    Layer (Alphabet J ν m × α) (Alphabet J ν m × β) (d^6) :=
  (Layer.blocks (Nat.pow_pos (L 0).positive)
    (fun i => repairLayer L m q (A' i) (B' (σ i)))).finish (Equiv.prodCongr (Equiv.refl _) σ)

theorem repairEdge_congruent (hL : Neutral q L) (m : ℕ) (σ : α ≃ β)
    (ha : ∀ i, Bounded a (A' i)) (hb : ∀ j, Bounded a (B' j)) :
    Layer.Compatible q (Layer.perm (Equiv.prodCongr (Equiv.refl _) σ))
      (repairEdge L m q σ A' B') := by
  have h := Layer.Compatible.identity_of_blocks (Nat.pow_pos (L 0).positive)
    (R := fun i => repairLayer L m q (A' i) (B' (σ i)))
    (fun i => repairLayer_neutral hL m (ha i) (hb _))
  exact h.finish_identity _

def repairError (J ν m q a b E : ℕ) :=
  6 * moveError J ν m (a+6*Word.repairRadius q a) b E

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [Module.Finite K U] {F : Mask → U →ₗ[K] V}

/-- Independent transports take a list from A' to D. The original
permutation is then applied on every buffer copy. -/
theorem buffered_edge_cost {D : α → Mask} (σ : α ≃ β)
    (R : α → Layer (Alphabet J ν m) (Alphabet J ν m) d) (hd : 0 < d) (hh : d ≤ H)
    (h : ∀ i, Cost F (repeatedList J ν m (A' i)) (repeatedList J ν m (D i)) (R i) H E)
    (hm : mismatch σ D B' ≤ mismatch σ A B) :
    Cost F (buffered J ν m A') (buffered J ν m B')
      ((Layer.blocks hd R).finish (Equiv.prodCongr (Equiv.refl _) σ)) H
      (Fintype.card α * E + Fintype.card (Alphabet J ν m) * mismatch σ A B * finrank K U) := by
  have hs := Cost.blocks (A := buffered J ν m A') (B := buffered J ν m D)
    (F := F) (R := R) (E := E) hd hh (fun i => h i)
  have ht := hs.finish (Equiv.prodCongr (Equiv.refl _) σ) (buffered J ν m B')
  have he : mismatch (Equiv.prodCongr (Equiv.refl _) σ)
      (buffered J ν m D) (buffered J ν m B') ≤
      Fintype.card (Alphabet J ν m) * mismatch σ A B :=
    (mismatch_repeated_left σ D B' (fun i : Alphabet J ν m => i.2.val)).trans_le
      (Nat.mul_le_mul_left _ hm)
  exact ht.mono le_rfl (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ he))

/-- Only the original number of mismatches is charged, together with
the six line moves. The common bound applies to all repaired edges. -/
theorem repairEdge_cost (hc : LineCost F L (Word.repairRadius q a) H E)
    (m : ℕ) (σ : α ≃ β)
    (ha : ∀ i, Bounded a (A' i)) (hb : ∀ j, Bounded a (B' j))
    (ha' : ∀ i, Congruent (q^2) (A' i) (A i)) (hb' : ∀ j, Congruent (q^2) (B' j) (B j)) :
    Cost F (buffered J ν m A') (buffered J ν m B') (repairEdge L m q σ A' B') (H^6)
      (Fintype.card α * repairError J ν m q a (finrank K U) E +
       Fintype.card (Alphabet J ν m) * mismatch σ A B * finrank K U) := by
  let D (i : α) := A' i * Word.run (Word.patched q (A' i) (B' (σ i)))
  have hd : d ≤ H := (hc 1 false 0 (by simp)).height.1
  exact buffered_edge_cost (D := D) (F := F) (A' := A') (B' := B')
    (E := repairError J ν m q a (finrank K U) E) σ
    (fun i => repairLayer L m q (A' i) (B' (σ i)))
    (Nat.pow_pos (L 0).positive) (Nat.pow_le_pow_left hd 6)
    (fun i => repairLayer_cost hc m (ha i) (hb (σ i)))
    (mismatch_patched σ ha' hb')

end Singmaster.Transport
