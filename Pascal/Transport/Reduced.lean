module

public import Pascal.Transport.Simulation

/-!
# Reduced interpolation parameters
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Mask Module

variable {α β ι : Type*} {q a J ν d H E j r m : ℕ}

structure Replacement (q a : ℕ) (A' A : α → Mask) : Prop where
  small : ∀ i, Bounded a (A' i)
  congruent : ∀ i, Congruent (q^2) (A' i) (A i)

theorem Replacement.canonical (hq : 0 < q) (ha : q^2 ≤ a) (A : α → Mask) :
    Replacement q a (fun i => reduce (q^2) (A i)) A :=
  ⟨fun _ => (reduce_bounded (Nat.pow_pos hq) _).mono ha, fun _ => reduce_congruent _ _⟩

theorem Replacement.relabel {A' A : α → Mask} (h : Replacement q a A' A) (f : β → α) :
    Replacement q a (A' ∘ f) (A ∘ f) :=
  ⟨fun i => h.small (f i), fun i => h.congruent (f i)⟩

def samples (J ν : ℕ) (g : ι → Mask) (b : Bool) (t : ℤ) (i : Node J ν × ι) : Mask :=
  lineList J ν (g i.2) b t i.1

def reducedSamples (q J ν : ℕ) (g : ι → Mask) (b : Bool) (t : ℤ) :
    Node J ν × ι → Mask :=
  samples J ν (fun i => reduce (q^2) (g i)) b (t % (q^2 : ℕ))

theorem replacement_samples (hq : 0 < q) (ha : 2*q^2+J ≤ a) (ν : ℕ)
    (g : ι → Mask) (b : Bool) (t : ℤ) :
    Replacement q a (reducedSamples q J ν g b t) (samples J ν g b t) := by
  refine ⟨?_, fun i => reduce_end (q^2) (g i.2) b i.1.1.val t⟩
  intro i
  have hi : (i.1.1.val : ℤ).natAbs ≤ J := by
    rw [Int.natAbs_natCast]
    exact i.1.1.isLt.le
  exact (reduce_size (Nat.pow_pos hq) (g i.2) b hi t).mono ha

def Reduces (q : ℕ) (L : Line J ν d) : Prop :=
  ∀ t : ℤ, Layer.Compatible q (L t) (L (t % (q^2 : ℕ)))

theorem reduces_of_congruent {L : Line J ν d}
    (h : ∀ t t' : ℤ, t ≡ t' [ZMOD (q : ℤ)] → Layer.Compatible q (L t) (L t')) :
    Reduces q L := by
  intro t
  apply h
  apply Int.modEq_iff_dvd.mpr
  have hd : (q : ℤ) ∣ (↑(q^2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, pow_two]
    exact dvd_mul_right _ _
  exact hd.trans (Int.mod_modEq _ _).symm.dvd

variable [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [Module.Finite K U] {F : Mask → U →ₗ[K] V} {L : Line J ν d}

theorem samples_cost (hc : LineCost F L a H E) (g : ι → Mask) (b : Bool)
    {t : ℤ} (ht : t.natAbs ≤ a) :
    Cost F (samples J ν g b 0) (samples J ν g b t) (Layer.repeated ι (L t)) H
      (Fintype.card ι * E) :=
  Cost.blocks (L t).positive (hc 1 b t ht).height.1 (R := fun _ : ι => L t)
    (fun i => hc (g i) b t ht)

theorem simulate_samples (hL : Reduces q L) (hc : LineCost F L (q^2) H E)
    (hq : 0 < q) (j r m : ℕ) (g : ι → Mask) (b : Bool) (t : ℤ) :
    Simulates F q j r m (reducedSamples q J ν g b 0) (reducedSamples q J ν g b t)
      (Layer.repeated ι (L t))
      (Layer.copies (Alphabet j r m) (Layer.repeated ι (L (t % (q^2 : ℕ)))))
      H (Fintype.card (Alphabet j r m) * (Fintype.card ι * E)) := by
  refine ⟨((hL t).repeated ι).copies _,?_⟩
  rw [reducedSamples, Int.zero_emod, reducedSamples]
  exact Cost.copies_left (fun u => samples_cost (hc.translate u)
    (fun i => reduce (q^2) (g i)) b (reduced_bound (Nat.pow_pos hq) t)) j r m

end Singmaster.Transport
