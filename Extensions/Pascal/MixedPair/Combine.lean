module

public import Pascal.MixedPair.Local

/-!
# One pair nonvanishing on a finite family of targets
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Graph MvPolynomial
open Singmaster.Pair (Controlled)

variable {K : Type*} [Field K] {τ : Type*}

private theorem avoid_scalar [Fintype K] (T : Finset τ) (φ : τ → Jet K →+* K)
    (hc : T.card < Fintype.card K) (f g : Jet K)
    (hs : ∀ t ∈ T, φ t f ≠ 0 ∨ φ t g ≠ 0) :
    ∃ e : K, ∀ t ∈ T, φ t (f + C e * g) ≠ 0 := by
  classical
  by_contra! bad
  choose t ht1 ht2 using bad
  have hinj : Function.Injective (fun x => (⟨t x, ht1 x⟩ : T)) := by
    intro x y he
    have heq : t x = t y := congrArg Subtype.val he
    by_contra hn
    have h₁ := ht2 x
    have h₂ := ht2 y
    rw [← heq] at h₂
    simp only [map_add, map_mul] at h₁ h₂
    have h₃ : φ (t x) (C x) * φ (t x) g = φ (t x) (C y) * φ (t x) g :=
      add_left_cancel (h₁.trans h₂.symm)
    have hg : φ (t x) g = 0 := by
      by_contra h
      exact hn (((φ (t x)).comp C).injective (mul_right_cancel₀ h h₃))
    rw [hg, mul_zero, add_zero] at h₁
    exact (hs _ (ht1 x)).elim (fun h => h h₁) (fun h => h hg)
  have hh := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe] at hh
  exact hc.not_ge hh

variable {p M A B c D U : ℕ} [Fact p.Prime] [CharP K p]

theorem Paired.zero : Paired p M A B c D U (0 : Jet K) 0 :=
  ⟨Controlled.zero, Controlled.zero, dvd_zero _, by intros; rfl⟩

theorem Paired.combine {a b e d : Jet K} (h₁ : Paired p M A B c D U a b)
    (h₂ : Paired p M A B c D U e d) (k : K) :
    Paired p M A B c D U (a + C k * e) (b + C k * d) := by
  obtain ⟨ha,hb,hd,he⟩ := h₁
  obtain ⟨hc,hd',hdiv,he'⟩ := h₂
  refine ⟨ha.plus (hc.scalar k), hb.plus (hd'.scalar k),
    dvd_add hd (dvd_mul_of_dvd_right hdiv _), ?_⟩
  intro R _ _ ψ hψ
  rw [map_add, map_add, map_mul, map_mul, he ψ hψ, he' ψ hψ]

/-- Avoid all the target kernels by repeated linear combinations. -/
theorem simultaneous [Fintype K] {T : Finset τ} {φ : τ → Jet K →+* K}
    (hc : T.card < Fintype.card K)
    (hs : ∀ t ∈ T, Succeeds p M A B c D U (φ t)) :
    ∃ a b : Jet K, Paired p M A B c D U a b ∧ ∀ t ∈ T, φ t a ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, 0, Paired.zero, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨a,b,hab,hf⟩ := ih
      ((Finset.card_le_card (Finset.subset_insert _ _)).trans_lt hc)
      (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    obtain ⟨e,d,hcd,hg⟩ := hs i (Finset.mem_insert_self _ _)
    obtain ⟨k,hk⟩ := avoid_scalar _ φ hc a e (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inr hg
      · exact Or.inl (hf j hj))
    exact ⟨_,_,hab.combine hcd k,hk⟩

end Singmaster.MixedPair
