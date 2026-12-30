module

public import Pascal.Cuts.Rank

/-!
# Active errors and their two kinds

The sum over all large discrepancy sets has an expansion indexed by
three labels per coordinate. Forgetting the color of an error recovers
its original discrepancy set.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

open Finset

abbrev Label := Option Bool

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

def active (p : σ → Label) : Finset σ := univ.filter fun b => p b ≠ none

def count (p : σ → Label) (u : Bool) : ℕ :=
  (univ.filter fun b => p b = some u).card

abbrev Heavy (σ : Type*) (t : ℕ) := {S : Finset σ // t < S.card}
abbrev Pattern (σ : Type*) [Fintype σ] (t : ℕ) := {p : σ → Label // t < (active p).card}

omit [DecidableEq σ] in
theorem active_card (p : σ → Label) : (active p).card = count p true + count p false := by
  classical
  have h := card_filter_add_card_filter_not (s := active p) (fun b => p b = some true)
  have ht : (active p).filter (fun b => p b = some true) =
      univ.filter (fun b => p b = some true) := by
    ext b
    simp [active]
    intro he
    simp [he]
  have hf : (active p).filter (fun b => ¬p b = some true) =
      univ.filter (fun b => p b = some false) := by
    ext b
    cases he : p b with
    | none => simp [active,he]
    | some v => cases v <;> simp [active,he]
  rw [ht, hf] at h
  exact h.symm

omit [DecidableEq σ] in
theorem count_le (p : σ → Label) (u : Bool) : count p u ≤ Fintype.card σ :=
  (card_le_univ _)

omit [DecidableEq σ] in
theorem pattern_cases {t : ℕ} (p : Pattern σ t) :
    t < 2 * count p.val true ∨ t < 2 * count p.val false := by
  have h := p.property
  rw [active_card] at h
  omega

theorem pattern_card (σ : Type*) [Fintype σ] [DecidableEq σ] (t : ℕ) :
    Fintype.card (Pattern σ t) ≤ 3^Fintype.card σ := by
  apply (Fintype.card_subtype_le _).trans
  simp [Label]

omit [DecidableEq σ] in
theorem count_prod (p : σ → Label) (u : Bool) (r s : ℕ) :
    (∏ b, if p b = some u then r else s) =
      r ^ count p u * s ^ (Fintype.card σ - count p u) := by
  rw [Finset.prod_ite, prod_const, prod_const]
  have h := card_filter_add_card_filter_not (s := (univ : Finset σ)) (fun b => p b = some u)
  rw [card_univ] at h
  unfold count
  rw [← h, Nat.add_sub_cancel_left]

theorem expand_set (g : σ → Label → K) (S : Finset σ) :
    (∏ b, if b ∈ S then g b (some true) + g b (some false) else g b none) =
      ∑ p : σ → Label, if active p = S then ∏ b, g b (p b) else 0 := by
  let e (b : σ) (u : Label) := if b ∈ S ↔ u ≠ none then g b u else 0
  have he (b : σ) :
      (if b ∈ S then g b (some true) + g b (some false) else g b none) = ∑ u, e b u := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    by_cases hb : b ∈ S <;> simp [e,hb]
  simp_rw [he]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro p _
  have heq : (∀ b, b ∈ S ↔ p b ≠ none) ↔ active p = S := by
    simp only [Finset.ext_iff, active, mem_filter, mem_univ, true_and]
    exact forall_congr' fun _ => iff_comm
  simp only [e, Fintype.prod_ite_zero, heq]

theorem expand_heavy (g : σ → Label → K) (t : ℕ) :
    (∑ S : Heavy σ t, ∏ b, if b ∈ S.val then g b (some true) + g b (some false)
      else g b none) =
    ∑ p : Pattern σ t, ∏ b, g b (p.val b) := by
  simp_rw [expand_set]
  rw [← sum_subtype (univ.filter fun S : Finset σ => t < S.card) (by simp)
    (fun S => ∑ p : σ → Label, if active p = S then ∏ b, g b (p b) else 0)]
  rw [← sum_subtype (univ.filter fun p : σ → Label => t < (active p).card) (by simp)
    (fun p => ∏ b, g b (p b))]
  rw [sum_comm, sum_filter]
  simp

end Singmaster.Cuts

