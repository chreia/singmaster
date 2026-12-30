module

public import Pascal.Transport.Layer
public import Mathlib.Algebra.BigOperators.ModEq

/-!
# Layer congruence after clearing denominators

The two layers can have different common denominators. Cross
multiplication also permits comparison of a repair with the identity.
-/

@[expose] public section

namespace Singmaster.Transport

open Matrix

variable {α β γ ι : Type*} {q d d' e e' : ℕ}

def Agree (q d e : ℕ) (R S : Matrix β α ℤ) : Prop :=
  ∀ i j, (e : ℤ) * R i j ≡ (d : ℤ) * S i j [ZMOD (q : ℤ)]

theorem Agree.mul [Fintype β] {R R' : Matrix β α ℤ} {S S' : Matrix γ β ℤ}
    (hS : Agree q e e' S S') (hR : Agree q d d' R R') :
    Agree q (d*e) (d'*e') (S*R) (S'*R') := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Nat.cast_mul, Nat.cast_mul,
    Finset.mul_sum, Finset.mul_sum]
  apply Int.ModEq.sum
  intro k _
  have h := (hS i k).mul (hR k j)
  convert h using 1 <;> ring

theorem Agree.blocks [DecidableEq ι] {R S : ι → Matrix β α ℤ}
    (h : ∀ i, Agree q d e (R i) (S i)) :
    Agree q d e (blockDiagonal R) (blockDiagonal S) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases hkl : k = l
  · subst l
    simpa only [blockDiagonal_apply_eq] using h k i j
  · simp [blockDiagonal_apply_ne _ _ _ hkl]

namespace Layer

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι]

def Compatible (q : ℕ) (R : Layer α β d) (S : Layer α β e) : Prop :=
  Agree q d e R.num S.num ∧ Agree q d e R.back S.back

theorem Compatible.refl (q : ℕ) (R : Layer α β d) : Compatible q R R :=
  ⟨fun _ _ => .rfl, fun _ _ => .rfl⟩

theorem Compatible.reverse {R : Layer α β d} {S : Layer α β e}
    (h : Compatible q R S) : Compatible q R.reverse S.reverse := ⟨h.2,h.1⟩

theorem Compatible.follow {R : Layer α β d} {R' : Layer α β d'}
    {S : Layer β γ e} {S' : Layer β γ e'} (hR : Compatible q R R')
    (hS : Compatible q S S') : Compatible q (R.follow S) (R'.follow S') :=
  ⟨hS.1.mul hR.1, by
    simpa only [Nat.mul_comm e d, Nat.mul_comm e' d'] using! hR.2.mul hS.2⟩

theorem Compatible.blocks (hd : 0 < d) (he : 0 < e) {R : ι → Layer α β d}
    {S : ι → Layer α β e} (h : ∀ i, Compatible q (R i) (S i)) :
    Compatible q (Layer.blocks hd R) (Layer.blocks he S) :=
  ⟨Agree.blocks (fun i => (h i).1), Agree.blocks (fun i => (h i).2)⟩

theorem Compatible.repeated (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Layer α β d}
    {S : Layer α β e} (h : Compatible q R S) : Compatible q (Layer.repeated ι R)
      (Layer.repeated ι S) :=
  Compatible.blocks _ _ (fun _ => h)

theorem Compatible.identity_of_blocks (hd : 0 < d) {R : ι → Layer α α d}
    (h : ∀ i, Compatible q (identity α) (R i)) :
    Compatible q (identity (α × ι)) (Layer.blocks hd R) := by
  have h' := Compatible.blocks Nat.zero_lt_one hd h
  unfold Compatible at h' ⊢
  simp only [Layer.blocks, identity_num, identity_back] at h' ⊢
  have he : blockDiagonal (fun _ : ι => (1 : Matrix α α ℤ)) = 1 := blockDiagonal_one
  rwa [he] at h'

/-- Conjugation by the exact same permutation in both directions
preserves the identity congruence even at boundary indices. -/
theorem Compatible.conjugate (σ : α ≃ β) {R : Layer β β d}
    (h : Compatible q (identity β) R) :
    Compatible q (identity α) (((perm σ).follow R).follow (perm σ.symm)) := by
  have h' := ((Compatible.refl q (perm σ)).follow h).follow (Compatible.refl q (perm σ.symm))
  unfold Compatible at h' ⊢
  simp only [Layer.follow, perm, identity_num, identity_back, Equiv.symm_symm,
    Matrix.one_mul, Matrix.mul_one, shuffle_inverse] at h' ⊢
  exact h'

end Layer
end Singmaster.Transport
