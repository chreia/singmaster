module

public import Pascal.Transport.Normal
public import Mathlib.Data.Rat.Floor

/-!
# Additive estimates on a fixed alphabet

The first parameter counts bits. The second bounds the error rank as a
fraction of the input dimension.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Module

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq ι]
  {d e q h h' E H : ℕ} {t t' : ℚ} {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

def Estimate (F : Mask → U →ₗ[K] V) (A B : α → Mask)
    (R : Layer α α d) (h : ℕ) (t : ℚ) : Prop :=
  ∃ E : ℕ, Cost F A B R (2^h) E ∧ (E : ℚ) ≤ t * Fintype.card α * finrank K U

namespace Estimate

variable {F : Mask → U →ₗ[K] V} {A B C : α → Mask}
  {R : Layer α α d} {S : Layer α α e}

theorem of_cost (hc : Cost F A B R H E) (hh : H ≤ 2^h)
    (he : (E : ℚ) ≤ t * Fintype.card α * finrank K U) :
    Estimate F A B R h t := ⟨E, hc.mono hh le_rfl, he⟩

theorem floor (hc : Estimate F A B R h t) :
    Cost F A B R (2^h) ⌊t * Fintype.card α * finrank K U⌋₊ := by
  obtain ⟨E,he,hle⟩ := hc
  exact he.mono le_rfl (Nat.le_floor hle)

theorem mono (hc : Estimate F A B R h t) (hh : h ≤ h') (he : t ≤ t') :
    Estimate F A B R h' t' := by
  obtain ⟨E,hc,hE⟩ := hc
  exact of_cost hc (Nat.pow_le_pow_right (by decide) hh) (hE.trans (by gcongr))

theorem castDen (hc : Estimate F A B R h t) (hd : d = e) :
    Estimate F A B (R.castDen hd) h t := by
  subst e
  exact hc

theorem reverse (hc : Estimate F A B R h t) :
    Estimate F B A R.reverse h t := by
  obtain ⟨E,hc,hE⟩ := hc
  exact ⟨E,hc.reverse,hE⟩

theorem translate (g : Mask) (hc : Estimate (fun u => F (g*u)) A B R h t) :
    Estimate F (fun i => g*A i) (fun j => g*B j) R h t := by
  obtain ⟨E,hc,hE⟩ := hc
  exact ⟨E,Cost.translate g hc,hE⟩

variable [Module.Finite K U]

theorem identity (F : Mask → U →ₗ[K] V) (A : α → Mask) :
    Estimate F A A (Layer.identity α) 0 0 :=
  ⟨0, Cost.identity F A, by simp⟩

theorem perm (F : Mask → U →ₗ[K] V) (A B : α → Mask) (σ : Equiv.Perm α)
    (hs : (mismatch σ A B : ℚ) ≤ t * Fintype.card α) :
    Estimate F A B (Layer.perm σ) 0 t := by
  refine ⟨_,Cost.perm F A B σ,?_⟩
  rw [Nat.cast_mul]
  gcongr

theorem follow (hc : Estimate F A B R h t) (hc' : Estimate F B C S h' t') :
    Estimate F A C (R.follow S) (h+h') (t+t') := by
  obtain ⟨E,hc,hE⟩ := hc
  obtain ⟨E',hc',hE'⟩ := hc'
  apply of_cost (hc.follow hc') (pow_add _ _ _).symm.le
  rw [Nat.cast_add, add_mul, add_mul]
  exact add_le_add hE hE'

theorem repeated (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hc : Estimate F A B R h t) :
    Estimate F (fun i => A i.1) (fun i => B i.1) (Layer.repeated ι R) h t := by
  obtain ⟨E,hc,hE⟩ := hc
  refine ⟨_,hc.repeated ι,?_⟩
  rw [Nat.cast_mul, Fintype.card_prod, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (Fintype.card ι))).trans_eq (by ring)

theorem relabel (hc : Estimate F A B R h t) (σ τ : β ≃ α) :
    Estimate F (A ∘ σ) (B ∘ τ) (R.relabel σ τ) h t := by
  obtain ⟨E,hc,hE⟩ := hc
  refine ⟨E,hc.relabel σ τ,?_⟩
  rwa [Fintype.card_congr σ]

theorem copies_left (hc : ∀ g : Mask, Estimate (fun u => F (g*u)) A B R h t) (J ν m : ℕ) :
    Estimate F (buffered J ν m A) (buffered J ν m B)
      (Layer.copies (Alphabet J ν m) R) h t := by
  have hh := Cost.copies_left (fun g => (hc g).floor) J ν m
  obtain ⟨E,_,hE⟩ := hc 1
  refine ⟨_,hh,?_⟩
  rw [Nat.cast_mul, @Fintype.card_prod (Alphabet J ν m) α _ _, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le ((Nat.cast_nonneg E).trans hE))
    (Nat.cast_nonneg (Fintype.card (Alphabet J ν m)))).trans_eq ?_
  ring

end Estimate
end Singmaster.Transport
