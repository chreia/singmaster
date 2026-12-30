module

public import Pascal.Transport.Bundle

/-!
# Congruent transport on an auxiliary buffer

A simulation gives a layer on the buffered alphabet. The congruence uses
the reference layer repeated over the same buffer indices. Both estimates
refer to the actual lists after replacing endpoints.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι]
  {d e d' e' q H E H' E' J ν m : ℕ} {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

structure Simulates (F : Mask → U →ₗ[K] V) (q J ν m : ℕ) (A : α → Mask) (B : β → Mask)
    (R : Layer α β d)
    (S : Layer (Alphabet J ν m × α) (Alphabet J ν m × β) e) (H E : ℕ) : Prop where
  compatible : Layer.Compatible q (Layer.copies (Alphabet J ν m) R) S
  cost : Cost F (buffered J ν m A) (buffered J ν m B) S H E

namespace Simulates

variable {F : Mask → U →ₗ[K] V} {A : α → Mask} {B : β → Mask} {C : γ → Mask}
  {R : Layer α β d} {S : Layer (Alphabet J ν m × α) (Alphabet J ν m × β) e}
  {R' : Layer β γ d'} {S' : Layer (Alphabet J ν m × β) (Alphabet J ν m × γ) e'}

theorem mono (h : Simulates F q J ν m A B R S H E) (hh : H ≤ H') (he : E ≤ E') :
    Simulates F q J ν m A B R S H' E' :=
  ⟨h.compatible,h.cost.mono hh he⟩

theorem castDen (h : Simulates F q J ν m A B R S H E) (hd : d = d') (he : e = e') :
    Simulates F q J ν m A B (R.castDen hd) (S.castDen he) H E := by
  subst d' e'
  exact h

theorem reverse (h : Simulates F q J ν m A B R S H E) :
    Simulates F q J ν m B A R.reverse S.reverse H E := by
  refine ⟨?_, h.cost.reverse⟩
  rw [Layer.copies_reverse]
  exact h.compatible.reverse

variable [Module.Finite K U]

theorem follow (h : Simulates F q J ν m A B R S H E)
    (h' : Simulates F q J ν m B C R' S' H' E') :
    Simulates F q J ν m A C (R.follow R') (S.follow S') (H*H') (E+E') := by
  refine ⟨?_, h.cost.follow h'.cost⟩
  rw [Layer.copies_follow]
  exact h.compatible.follow h'.compatible

theorem blocks {A : α × ι → Mask} {B : β × ι → Mask} (hd : 0 < d) (he : 0 < e)
    (hh : e ≤ H) {R : ι → Layer α β d}
    {S : ι → Layer (Alphabet J ν m × α) (Alphabet J ν m × β) e}
    (h : ∀ i, Simulates F q J ν m (fun x => A (x,i)) (fun y => B (y,i)) (R i) (S i) H E) :
    Simulates F q J ν m A B (Layer.blocks hd R) (Layer.bundled he S) H
      (Fintype.card ι * E) :=
  ⟨Layer.Compatible.bundled hd he (fun i => (h i).compatible),
    Cost.bundled (X := buffered J ν m A) (Y := buffered J ν m B) (R := S)
      he hh (fun i => (h i).cost)⟩

theorem repeated (ι : Type*) [Fintype ι] [DecidableEq ι]
    (h : Simulates F q J ν m A B R S H E) :
    Simulates F q J ν m (fun i => A i.1) (fun j => B j.1) (Layer.repeated ι R)
      (Layer.bundled S.positive (fun _ : ι => S)) H (Fintype.card ι * E) :=
  blocks R.positive S.positive h.cost.height.1 (fun _ => h)

theorem perm {a : ℕ} {L : Line J ν e} {A' : α → Mask} {B' : β → Mask}
    (hL : Neutral q L) (hc : LineCost F L (Word.repairRadius q a) H E)
    (m : ℕ) (σ : α ≃ β)
    (ha : ∀ i, Bounded a (A' i)) (hb : ∀ j, Bounded a (B' j))
    (ha' : ∀ i, Congruent (q^2) (A' i) (A i)) (hb' : ∀ j, Congruent (q^2) (B' j) (B j)) :
    Simulates F q J ν m A' B' (Layer.perm σ) (repairEdge L m q σ A' B') (H^6)
      (Fintype.card α * repairError J ν m q a (finrank K U) E +
       Fintype.card (Alphabet J ν m) * mismatch σ A B * finrank K U) := by
  refine ⟨?_,repairEdge_cost hc m σ ha hb ha' hb'⟩
  rw [Layer.copies_perm]
  exact repairEdge_congruent hL m σ ha hb

end Simulates
end Singmaster.Transport
