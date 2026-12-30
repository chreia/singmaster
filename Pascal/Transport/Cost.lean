module

public import Pascal.Transport.Height
public import Pascal.Transport.Compatible
public import Pascal.Transport.Rank

/-!
# Two-sided transport estimates

The integer E bounds the rank before dividing by the product of the
list length and the input packet dimension.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Matrix Finset Module

variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι]
  {d e H H' E E' : ℕ} {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

structure Cost (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask)
    (R : Layer α β d) (H E : ℕ) : Prop where
  height : R.Height H
  forward : error F A B R.num ≤ E
  backward : error F B A R.back ≤ E

namespace Layer

def castDen (R : Layer α β d) (h : d = e) : Layer α β e where
  num := R.num
  back := R.back
  positive := h ▸ R.positive
  left := by rw [← h]; exact R.left
  right := by rw [← h]; exact R.right

theorem Compatible.castDen {q d' e' : ℕ} {R : Layer α β d} {S : Layer α β e}
    (h : Compatible q R S) (hr : d = d') (hs : e = e') :
    Compatible q (R.castDen hr) (S.castDen hs) := by
  subst d' e'
  exact h

def bordered {τ : Type*} [Fintype τ] [DecidableEq τ]
    (R : Layer β γ d) (σ : α ≃ β) (τ' : γ ≃ τ) : Layer α τ d :=
  (((perm σ).follow R).follow (perm τ')).castDen (by simp)

theorem Compatible.bordered {τ : Type*} [Fintype τ] [DecidableEq τ] {q : ℕ}
    {R : Layer β γ d} {S : Layer β γ e} (h : Compatible q R S) (σ : α ≃ β) (τ' : γ ≃ τ) :
    Compatible q (R.bordered σ τ') (S.bordered σ τ') :=
  (((Compatible.refl q (perm σ)).follow h).follow
    (Compatible.refl q (perm τ'))).castDen _ _

theorem Compatible.bordered_identity {q : ℕ} {R : Layer β β d}
    (h : Compatible q (identity β) R) (σ : α ≃ β) :
    Compatible q (identity α) (R.bordered σ σ.symm) :=
  (h.conjugate σ).castDen rfl _

end Layer

namespace Cost

variable {F : Mask → U →ₗ[K] V} {A : α → Mask} {B : β → Mask}
  {C : γ → Mask} {R : Layer α β d} {S : Layer β γ e}

theorem mono (h : Cost F A B R H E) (hh : H ≤ H') (he : E ≤ E') :
    Cost F A B R H' E' :=
  ⟨h.height.mono hh, h.forward.trans he, h.backward.trans he⟩

theorem castDen (h : Cost F A B R H E) (hd : d = e) : Cost F A B (R.castDen hd) H E := by
  subst e
  exact h

theorem reverse (h : Cost F A B R H E) : Cost F B A R.reverse H E :=
  ⟨h.height.reverse,h.backward,h.forward⟩

variable [Module.Finite K U]

theorem follow (h : Cost F A B R H E) (h' : Cost F B C S H' E') :
    Cost F A C (R.follow S) (H*H') (E+E') := by
  refine ⟨h.height.follow h'.height, ?_, ?_⟩
  · exact (error_mul F A B C R.num S.num).trans (Nat.add_le_add h.forward h'.forward)
  · rw [Nat.add_comm]
    exact (error_mul F C B A S.back R.back).trans (Nat.add_le_add h'.backward h.backward)

theorem perm (F : Mask → U →ₗ[K] V) (A : α → Mask) (B : β → Mask) (σ : α ≃ β) :
    Cost F A B (Layer.perm σ) 1 (mismatch σ A B * finrank K U) :=
  ⟨Layer.height_perm σ, error_shuffle _ _ _ _,
    (error_shuffle F B A σ.symm).trans_eq (by rw [mismatch_symm])⟩

theorem identity (F : Mask → U →ₗ[K] V) (A : α → Mask) :
    Cost F A A (Layer.identity α) 1 0 := by
  have hh := perm F A A (Equiv.refl α)
  simpa only [mismatch, Equiv.refl_apply, ne_eq, not_true_eq_false,
    filter_false, card_empty, Nat.zero_mul] using! hh

theorem blocks {A : α × ι → Mask} {B : β × ι → Mask}
    (hd : 0 < d) (hh : d ≤ H) {R : ι → Layer α β d}
    (h : ∀ i, Cost F (fun x => A (x,i)) (fun y => B (y,i)) (R i) H E) :
    Cost F A B (Layer.blocks hd R) H (Fintype.card ι * E) :=
  ⟨Layer.height_blocks (R := R) hd hh (fun i => (h i).height),
    error_blocks_le F A B (fun i => (R i).num) (fun i => (h i).forward),
    error_blocks_le F B A (fun i => (R i).back) (fun i => (h i).backward)⟩

theorem repeated (ι : Type*) [Fintype ι] [DecidableEq ι] (h : Cost F A B R H E) :
    Cost F (fun x => A x.1) (fun y => B y.1) (Layer.repeated ι R) H (Fintype.card ι * E) :=
  blocks R.positive h.height.1 (fun _ => h)

theorem bordered {τ : Type*} [Fintype τ] [DecidableEq τ] {R : Layer β γ d}
    (h : Cost F B C R H E) (σ : α ≃ β) (τ' : γ ≃ τ) (A : α → Mask) (D : τ → Mask) :
    Cost F A D (R.bordered σ τ') H
      (mismatch σ A B * finrank K U + E + mismatch τ' C D * finrank K U) := by
  have h' := (((perm F A B σ).follow h).follow (perm F C D τ')).castDen
    (show 1*d*1 = d by simp)
  simpa only [Nat.one_mul, Nat.mul_one] using! h'

end Cost
end Singmaster.Transport
