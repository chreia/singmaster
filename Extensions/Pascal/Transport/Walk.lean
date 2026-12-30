module

public import Pascal.Transport.Movement

/-!
# Following a word on one repeated alphabet
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

variable {J ν m d a H E r q ℓ M : ℕ} {L : Line J ν d}

def walk (L : Line J ν d) (m : ℕ) (u : Mask) :
    (w : Word) → Layer (Alphabet J ν m) (Alphabet J ν m) (d ^ w.length)
  | [] => Layer.identity _
  | s :: w => ((movement L m u s.1 s.2).follow
      (walk L m (u * axis s.1 s.2) w)).castDen (by rw [List.length_cons, pow_succ'])

theorem Layer.Compatible.neutral_follow {α : Type*} [Fintype α] [DecidableEq α]
    {e : ℕ} {R : Layer α α d} {S : Layer α α e}
    (hr : Compatible q (identity α) R) (hs : Compatible q (identity α) S) :
    Compatible q (identity α) (R.follow S) := by
  have hh := hr.follow hs
  unfold Compatible at hh ⊢
  simp only [Layer.follow, identity_num, identity_back, Matrix.one_mul] at hh ⊢
  exact hh

theorem walk_neutral (hL : Neutral ℓ L) (m : ℕ) (u : Mask)
    {w : Word} (hw : Word.Controlled ℓ r w) :
    Layer.Compatible ℓ (Layer.identity _) (walk L m u w) := by
  induction w generalizing u with
  | nil => exact .refl _ _
  | cons s w ih =>
    obtain ⟨hs,hw⟩ := Word.controlled_cons.mp hw
    rw [walk]
    exact ((movement_neutral hL m u s.1 hs.2).neutral_follow
      (ih (u * axis s.1 s.2) hw)).castDen rfl _

/-- The six repair moves all use the same repetitions. -/
def repairLayer (L : Line J ν d) (m ℓ : ℕ) (u v : Mask) :
    Layer (Alphabet J ν m) (Alphabet J ν m) (d^6) :=
  walk L m u (Word.patched ℓ u v)

/-- Expansion by the chosen large symbol, before matching the product. -/
def expandLayer (L : Line J ν d) (m : ℕ) (g : Symbol M) :
    Layer (Alphabet J ν m) (Alphabet J ν m) (d^10) :=
  walk L m 1 (Word.expansion M g.val)

theorem repairLayer_neutral (hL : Neutral ℓ L) (m : ℕ) {u v : Mask}
    (hu : Bounded a u) (hv : Bounded a v) :
    Layer.Compatible ℓ (Layer.identity _) (repairLayer L m ℓ u v) :=
  walk_neutral hL m u (Word.patched_controlled ℓ hu hv)

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [Module.Finite K U] {F : Mask → U →ₗ[K] V}

theorem walk_cost (hc : LineCost F L r H E) (m : ℕ)
    {s : ℕ} {u : Mask} {w : Word} (hu : Bounded s u) (hw : Word.Controlled ℓ r w)
    (ha : s+w.length*r ≤ a) :
    Cost F (repeatedList J ν m u) (repeatedList J ν m (u * Word.run w))
      (walk L m u w) (H^w.length) (w.length * moveError J ν m a (finrank K U) E) := by
  induction w generalizing s u with
  | nil =>
    rw [walk, Word.run_nil, mul_one]
    exact (Cost.identity _ _).mono (by simp) (by simp)
  | cons z w ih =>
    obtain ⟨hz,hw⟩ := Word.controlled_cons.mp hw
    rw [List.length_cons, Nat.succ_mul] at ha
    have h₁ := movement_cost hc (hu.mono (show s ≤ a by omega)) m z.1 hz.1
    have h₂ := ih (hu.mul (bounded_axis z.1 hz.1)) hw (by omega)
    rw [walk, Word.run_cons, ← mul_assoc]
    apply ((h₁.follow h₂).castDen _).mono
    · rw [List.length_cons, pow_succ' H]
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem expandLayer_cost (hc : LineCost F L M H E) (m : ℕ) (g : Symbol M) :
    Cost F (fun i => i.2.val) (repeatedList J ν m g.val) (expandLayer L m g)
      (H^10) (10 * moveError J ν m (10*M) (finrank K U) E) := by
  have hs := walk_cost hc m (bounded_one 0) (Word.expansion_controlled g.property)
    (show 0+(Word.expansion M g.val).length*M ≤ 10*M by simp)
  rw [Word.run_expansion, one_mul] at hs
  rw [show repeatedList J ν m 1 = fun i => i.2.val by funext i; simp [repeatedList]] at hs
  exact hs

theorem repairLayer_cost (hc : LineCost F L (Word.repairRadius ℓ a) H E)
    (m : ℕ) {u v : Mask} (hu : Bounded a u) (hv : Bounded a v) :
    Cost F (repeatedList J ν m u)
      (repeatedList J ν m (u * Word.run (Word.patched ℓ u v)))
      (repairLayer L m ℓ u v) (H^6)
      (6 * moveError J ν m (a+6*Word.repairRadius ℓ a) (finrank K U) E) :=
  walk_cost hc m hu (Word.patched_controlled ℓ hu hv) le_rfl

end Singmaster.Transport
