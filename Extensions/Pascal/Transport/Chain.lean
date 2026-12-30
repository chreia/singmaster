module

public import Pascal.Transport.Rates
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Composition along a finite path
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

variable {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq α] [DecidableEq Q]
  {n q : ℕ}

namespace Layer

def chain : (n : ℕ) → (d : Fin n → ℕ) → ((i : Fin n) → Layer α α (d i)) →
    Layer α α (∏ i, d i)
  | 0, d, _ => (identity α).castDen (by simp)
  | n+1, d, R =>
      ((R 0).follow (chain n (fun i => d i.succ) (fun i => R i.succ))).castDen
        (Fin.prod_univ_succ d).symm

theorem copies_castDen (Q : Type*) [Fintype Q] [DecidableEq Q]
    {d e : ℕ} (R : Layer α α d) (h : d = e) :
    copies Q (R.castDen h) = (copies Q R).castDen h := by
  subst e
  rfl

theorem copies_identity (Q α : Type*) [Fintype Q] [Fintype α]
    [DecidableEq Q] [DecidableEq α] : copies Q (identity α) = identity (Q × α) :=
  copies_perm Q (Equiv.refl _)

theorem copies_chain (Q : Type*) [Fintype Q] [DecidableEq Q]
    (d : Fin n → ℕ) (R : (i : Fin n) → Layer α α (d i)) :
    copies Q (chain n d R) = chain n d (fun i => copies Q (R i)) := by
  induction n with
  | zero => rw [chain, chain, copies_castDen, copies_identity]
  | succ n ih => rw [chain, chain, copies_castDen, copies_follow, ih]

theorem Compatible.chain {d e : Fin n → ℕ}
    {R : (i : Fin n) → Layer α α (d i)} {S : (i : Fin n) → Layer α α (e i)}
    (h : ∀ i, Compatible q (R i) (S i)) :
    Compatible q (Layer.chain n d R) (Layer.chain n e S) := by
  induction n with
  | zero =>
    rw [Layer.chain, Layer.chain]
    exact (Compatible.refl q (identity α)).castDen _ _
  | succ n ih =>
    rw [Layer.chain, Layer.chain]
    exact ((h 0).follow (ih (fun i => h i.succ))).castDen _ _

theorem Compatible.copies_chain {d e : Fin n → ℕ}
    {R : (i : Fin n) → Layer α α (d i)} {S : (i : Fin n) → Layer (Q × α) (Q × α) (e i)}
    (h : ∀ i, Compatible q (Layer.copies Q (R i)) (S i)) :
    Compatible q (Layer.copies Q (Layer.chain n d R)) (Layer.chain n e S) := by
  rw [Layer.copies_chain]
  exact Compatible.chain h

end Layer

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
  {F : Mask → U →ₗ[K] V}

theorem Estimate.chain {d h : Fin n → ℕ} {t : Fin n → ℚ}
    {R : (i : Fin n) → Layer α α (d i)}
    (A : Fin (n+1) → α → Mask)
    (hc : ∀ i : Fin n, Estimate F (A i.castSucc) (A i.succ) (R i) (h i) (t i)) :
    Estimate F (A 0) (A (Fin.last n)) (Layer.chain n d R) (∑ i, h i) (∑ i, t i) := by
  induction n with
  | zero =>
    rw [Layer.chain]
    apply ((Estimate.identity F (A 0)).castDen _).mono <;> simp
  | succ n ih =>
    rw [Layer.chain, Fin.sum_univ_succ h, Fin.sum_univ_succ t]
    have ht := ih (h := fun i => h i.succ) (t := fun i => t i.succ)
      (d := fun i => d i.succ) (R := fun i => R i.succ)
      (fun i => A i.succ) (fun i => hc i.succ)
    exact ((hc 0).follow ht).castDen _

end Singmaster.Transport
