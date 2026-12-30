module

public import Pascal.Transport.Fixed

/-!
# The same box orders for the reference and auxiliary paths
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Module

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq ι]
  {D J ν m M d e q j r W a H E P Z : ℕ}

theorem Layer.copies_relabel (ι : Type*) [Fintype ι] [DecidableEq ι]
    (R : Layer α α d) (σ τ : β ≃ α) :
    copies ι (R.relabel σ τ) =
      (copies ι R).relabel (Equiv.prodCongr (Equiv.refl ι) σ)
        (Equiv.prodCongr (Equiv.refl ι) τ) := by
  apply Layer.ext
  · ext ⟨i,x⟩ ⟨k,y⟩
    rw [copies_num, relabel_num, relabel_num]
    exact (copies_num R i k (σ y) (τ x)).symm
  · ext ⟨i,x⟩ ⟨k,y⟩
    rw [copies_back, relabel_back, relabel_back]
    exact (copies_back R i k (σ x) (τ y)).symm

theorem pairedPositive (L : Line J ν d) (T : Line j r e) : 0 < pairedSize d e :=
  Nat.mul_pos (paired_pos (L 0).positive (T 0).positive) (Nat.pow_pos (T 0).positive)

def slice {γ : Type*} (σ : Fin D ≃ γ × ι) (A : Fin D → Mask) (k : ι) (i : γ) :=
  A (σ.symm (i,k))

def Layer.placeBundle (he : 0 < e) (R : ι → Layer (β × α) (β × α) e)
    (σ τ : Fin D ≃ α × ι) : Layer (β × Fin D) (β × Fin D) e :=
  (Layer.bundled he R).relabel
    (Equiv.prodCongr (Equiv.refl _) σ) (Equiv.prodCongr (Equiv.refl _) τ)

def fixedHelper (L : Line J ν d) (T : Line j r e) (q W : ℕ)
    (hp : 0 < D) (hd : order J ν m M ∣ D) (c : Mask) (A' B' : Fin D → Mask) :
    Layer (Alphabet j r W × Fin D) (Alphabet j r W × Fin D) (pairedSize d e) :=
  let σ := front hp hd
  let τ := rear hp hd
  Layer.placeBundle (pairedPositive L T) (fun k => pairedExpansion L T q W m M c
     (slice σ A' k) (slice τ B' k)) σ τ

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
  {F : Mask → U →ₗ[K] V} {L : Line J ν d} {T : Line j r e}

theorem Simulates.relabel {A B : α → Mask} {R : Layer α α d}
    {S : Layer (Alphabet j r W × α) (Alphabet j r W × α) e}
    (h : Simulates F q j r W A B R S H E) (σ τ : β ≃ α) :
    Simulates F q j r W (A ∘ σ) (B ∘ τ) (R.relabel σ τ)
      (S.relabel (Equiv.prodCongr (Equiv.refl _) σ) (Equiv.prodCongr (Equiv.refl _) τ)) H E := by
  refine ⟨?_, h.cost.relabel (Equiv.prodCongr (Equiv.refl _) σ) (Equiv.prodCongr (Equiv.refl _) τ)⟩
  rw [Layer.copies_relabel]
  exact h.compatible.relabel _ _

omit [Fintype ι] [DecidableEq ι] in
theorem replacement_slice {γ : Type*} (σ : Fin D ≃ γ × ι)
    {A' : Fin D → Mask} {X : γ → Mask} {c : Mask}
    (hσ : ∀ i, X (σ i).1 = canonical D m i)
    (hA : Replacement q a A' (fun i => c * canonical D m i)) (k : ι) :
    Replacement q a (slice σ A' k) (fun i => c * X i) := by
  refine ⟨fun i => hA.small _, fun i => ?_⟩
  have h := hA.congruent (σ.symm (i,k))
  rw [← hσ, Equiv.apply_symm_apply] at h
  exact h

theorem simulate_fixed (hc : Assistance F q a L T H E P Z) (W : ℕ)
    (hp : 0 < D) (hd : order J ν m M ∣ D) (hm : m ≤ M) (c : Mask)
    {A' B' : Fin D → Mask}
    (hA : Replacement q a A' (fun i => c * canonical D m i))
    (hB : Replacement q a B' (fun i => c * canonical D M i)) :
    Simulates F q j r W A' B' (fixedStep L hp hd)
      (fixedHelper L T q W hp hd c A' B') (pairedSize H P)
      (Fintype.card (Extra D J ν m M) *
        pairedExpandError J ν m M j r W q a (finrank K U) E Z) := by
  have hd' : d ≤ H := (hc.samples 1 false 0 (by simp)).height.1
  have he : e ≤ P := (hc.repairs 1 false 0 (by simp)).height.1
  have hs : pairedSize d e ≤ pairedSize H P := by unfold pairedSize; gcongr
  have hh := Simulates.blocks (q := q) (F := F)
    (A := A' ∘ (front hp hd).symm) (B := B' ∘ (rear hp hd).symm)
    (R := fun _ : Extra D J ν m M => expansion L m M)
    (S := fun k => pairedExpansion L T q W m M c
       (slice (front hp hd) A' k) (slice (rear hp hd) B' k))
    (Nat.pow_pos (L 0).positive) (pairedPositive L T) hs
    (fun k => simulate_expansion hc W hm c
      (replacement_slice (front hp hd) (front_label hp hd) hA k)
      (replacement_slice (rear hp hd) (rear_label hp hd) hB k))
  have hr := hh.relabel (front hp hd) (rear hp hd)
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using! hr

end Singmaster.Transport
