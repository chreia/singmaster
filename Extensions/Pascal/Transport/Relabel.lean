module

public import Pascal.Transport.Edge

/-!
# Reordering lists without changing their estimates
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Matrix Finset Module

variable {α β γ ι κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] [Fintype κ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι] [DecidableEq κ]
  {d e q H E : ℕ}

namespace Layer

@[ext] theorem ext {R S : Layer α β d} (hf : R.num = S.num) (hb : R.back = S.back) : R = S := by
  cases R; cases S; congr

def relabel (R : Layer α β d) (σ : ι ≃ α) (τ : κ ≃ β) : Layer ι κ d :=
  R.bordered σ τ.symm

omit [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype κ] in
theorem permute_mul (R : Matrix β α ℤ) (σ : ι ≃ α) (τ : κ ≃ β) :
    shuffle τ.symm * (R * shuffle σ) = R.submatrix τ σ := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single (τ i)]
  · rw [shuffle_apply, τ.symm_apply_apply, ite_eq_left rfl, one_mul,
      Matrix.mul_apply, sum_eq_single (σ j)]
    · simp
    · intro k _ hne
      simp [Ne.symm hne]
    · simp
  · intro k _ hne
    rw [shuffle_apply, ite_eq_right (fun he => hne (τ.symm_apply_eq.mp he)), zero_mul]
  · simp

theorem relabel_num (R : Layer α β d) (σ : ι ≃ α) (τ : κ ≃ β) :
    (R.relabel σ τ).num = R.num.submatrix τ σ :=
  permute_mul _ _ _

theorem relabel_back (R : Layer α β d) (σ : ι ≃ α) (τ : κ ≃ β) :
    (R.relabel σ τ).back = R.back.submatrix σ τ := by
  change shuffle σ.symm * R.back * shuffle τ = _
  rw [Matrix.mul_assoc, permute_mul]

theorem Compatible.relabel {R : Layer α β d} {S : Layer α β e} (h : Compatible q R S)
    (σ : ι ≃ α) (τ : κ ≃ β) : Compatible q (R.relabel σ τ) (S.relabel σ τ) :=
  h.bordered _ _

def copies (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Layer α β d) :
    Layer (ι × α) (ι × β) d :=
  (repeated ι R).relabel (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem copies_num (R : Layer α β d) (i j : ι) (a : α) (b : β) :
    (copies ι R).num (i,b) (j,a) = if i=j then R.num b a else 0 := by
  rw [copies, relabel_num]
  rfl

theorem copies_back (R : Layer α β d) (i j : ι) (a : α) (b : β) :
    (copies ι R).back (i,a) (j,b) = if i=j then R.back a b else 0 := by
  rw [copies, relabel_back]
  rfl

theorem copies_perm (ι : Type*) [Fintype ι] [DecidableEq ι] (σ : α ≃ β) :
    copies ι (perm σ) = perm (Equiv.prodCongr (Equiv.refl ι) σ) := by
  apply Layer.ext
  · ext ⟨i,b⟩ ⟨j,a⟩
    rw [copies_num]
    by_cases h : i = j
    · subst j; simp [perm]
    · simp [perm, h, Ne.symm h]
  · ext ⟨i,a⟩ ⟨j,b⟩
    rw [copies_back]
    by_cases h : i = j
    · subst j; simp [perm]
    · simp [perm, h, Ne.symm h]

theorem copies_follow (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Layer α β d)
    (S : Layer β γ e) :
    copies ι (R.follow S) = (copies ι R).follow (copies ι S) := by
  apply Layer.ext
  · change _ = (copies ι S).num * (copies ι R).num
    rw [copies, copies, copies, relabel_num, relabel_num, relabel_num,
      Matrix.submatrix_mul_equiv]
    exact congrArg (fun A => A.submatrix (Equiv.prodComm ι γ) (Equiv.prodComm ι α))
      (blockDiagonal_mul (fun _ : ι => S.num) (fun _ => R.num))
  · change _ = (copies ι R).back * (copies ι S).back
    rw [copies, copies, copies, relabel_back, relabel_back, relabel_back,
      Matrix.submatrix_mul_equiv]
    exact congrArg (fun A => A.submatrix (Equiv.prodComm ι α) (Equiv.prodComm ι γ))
      (blockDiagonal_mul (fun _ : ι => R.back) (fun _ => S.back))

theorem copies_reverse (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Layer α β d) :
    copies ι R.reverse = (copies ι R).reverse := by
  apply Layer.ext
  · change _ = (copies ι R).back
    rw [copies, copies, relabel_num, relabel_back]
    rfl
  · change _ = (copies ι R).num
    rw [copies, copies, relabel_num, relabel_back]
    rfl

theorem Compatible.copies (ι : Type*) [Fintype ι] [DecidableEq ι]
    {R : Layer α β d} {S : Layer α β e} (h : Compatible q R S) :
    Compatible q (Layer.copies ι R) (Layer.copies ι S) :=
  (h.repeated ι).relabel _ _

end Layer

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [Module.Finite K U] {F : Mask → U →ₗ[K] V} {A : α → Mask} {B : β → Mask}
  {R : Layer α β d}

theorem Cost.relabel (h : Cost F A B R H E) (σ : ι ≃ α) (τ : κ ≃ β) :
    Cost F (A ∘ σ) (B ∘ τ) (R.relabel σ τ) H E := by
  have h₀ := h.bordered σ τ.symm (A ∘ σ) (B ∘ τ)
  apply h₀.mono le_rfl
  simp [mismatch]

end Singmaster.Transport
