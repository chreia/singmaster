module

public import Pascal.Packet.Bank

/-!
# Common and individual errors in a composite path

If all paths in one channel begin with the same matrix, the first
discrepancy contributes only its own rank to the joint map over
all centers. The remainder is estimated separately at each center.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Singmaster.Cuts Module

variable {K U V W X Y Z Λ σ A B : Type*} [Field K]

theorem shared_rank [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (D : U →ₗ[K] V) (S : Λ → V →ₗ[K] W) :
    finrank K (LinearMap.pi (fun l => (S l).comp D)).range ≤ finrank K D.range := by
  let T := (LinearMap.pi S).comp D.range.subtype
  have hs : (LinearMap.pi (fun l => (S l).comp D)).range ≤ T.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨D.rangeRestrict v,rfl⟩
  exact (Submodule.finrank_mono hs).trans T.finrank_range_le

variable [Fintype X] [Fintype Z]

theorem split_path [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V]
    (F : Mask → U →ₗ[K] V) (a : X → Mask) (b : σ → Z → Mask) (d : Λ → σ → Y → Mask)
    (P : σ → Matrix Z X ℤ) (S : Λ → σ → Matrix Y Z ℤ) (R : Λ → σ → Matrix Y X ℤ)
    (h : ∀ l t, R l t = S l t * P t) {r s : ℕ}
    (hp : ∀ t, error F a (b t) (P t) ≤ r)
    (hs : ∀ l t, error F (b t) (d l t) (S l t) ≤ s) :
    ∃ C E : Λ → σ → (X → U) →ₗ[K] (Y → V),
      (∀ l t, discrepancy F a (d l t) (R l t) = C l t + E l t) ∧
      (∀ t, finrank K (LinearMap.pi (fun l => C l t)).range ≤ r) ∧
      (∀ l t, finrank K (E l t).range ≤ s) := by
  let C := fun l t => (Transport.action K V (S l t)).comp (discrepancy F a (b t) (P t))
  let E := fun l t => (discrepancy F (b t) (d l t) (S l t)).comp (Transport.action K U (P t))
  refine ⟨C,E,?_,?_,?_⟩
  · intro l t
    rw [h]
    exact discrepancy_mul F a (b t) (d l t) _ _
  · intro t
    exact (shared_rank (discrepancy F a (b t) (P t))
      (fun l => Transport.action K V (S l t))).trans (hp t)
  · intro l t
    exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans (hs l t)

variable [DecidableEq X] {p N a r s : ℕ} [Fact p.Prime] [CharP K p]
    (input : X → A) (output : Y → B) (source : A → Mask) (target : Λ → σ → B → Mask)
    (c : Λ → σ → K) (mid : σ → Z → Mask)

local notation "F" => (fun m => fullSection N a (reduceMask p K m))

theorem path_repair (P : σ → Matrix Z X ℤ) (S : Λ → σ → Matrix Y Z ℤ)
    (R : Λ → σ → Matrix Y X ℤ)
    (h : ∀ l t, R l t = S l t * P t)
    (hp : ∀ t, error F (source ∘ input) (mid t) (P t) ≤ r)
    (hs : ∀ l t, error F (mid t) (target l t ∘ output) (S l t) ≤ s) :
    Nonempty ((packetBank p N a K input output source target R c).Repair r s) := by
  obtain ⟨C,E,hd,hc,he⟩ := split_path F (source ∘ input) mid
    (fun l t => target l t ∘ output) P S R h hp hs
  exact ⟨bankRepair p N a K input output source target R c C E hd hc he⟩

theorem cost_repair [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    {d e H H' : ℕ} (P : σ → Layer X Z d) (S : Λ → σ → Layer Z Y e)
    (hp : ∀ t, Cost F (source ∘ input) (mid t) (P t) H r)
    (hs : ∀ l t, Cost F (mid t) (target l t ∘ output) (S l t) H' s) :
    Nonempty ((packetBank p N a K input output source target
      (fun l t => ((P t).follow (S l t)).num) c).Repair r s) :=
  path_repair input output source target c mid (fun t => (P t).num) (fun l t => (S l t).num)
    _ (fun _ _ => rfl) (fun t => (hp t).forward) (fun l t => (hs l t).forward)

end Singmaster.Packet

