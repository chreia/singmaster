module

public import Pascal.Hermite.Layer

/-!
# Counting triangular packet columns

A pivot can prescribe any small packet at a node and order while
killing all earlier orders. Successive correction therefore makes
the observations of kernel vectors surject onto the full rectangle.
-/

@[expose] public section

namespace Singmaster.Hermite

open LinearMap Module Finset

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] {k ν : ℕ}

def Pivots (δ : V →ₗ[K] W) (π : V →ₗ[K] (Index k ν → U)) : Prop :=
  ∀ (i : Index k ν) (u : U), ∃ x : V, δ x = 0 ∧
    ∀ j, j.2.val ≤ i.2.val → π x j = if j = i then u else 0

theorem Pivots.fill {δ : V →ₗ[K] W} {π : V →ₗ[K] (Index k ν → U)}
    (h : Pivots δ π) (z : Index k ν → U) : ∃ x : V, δ x = 0 ∧ π x = z := by
  have aux (r d : ℕ) (hd : d+r = ν) (y : Index k ν → U)
      (hy : ∀ i, i.2.val < d → y i = 0) : ∃ x : V, δ x = 0 ∧ π x = y := by
    induction r generalizing d y with
    | zero =>
      refine ⟨0, map_zero _, ?_⟩
      rw [map_zero]
      exact funext fun i => (hy i (by have := i.2.isLt; omega)).symm
    | succ r ih =>
      let s : Fin ν := ⟨d,by omega⟩
      choose v hz hv using fun i : Fin k => h (i,s) (y (i,s))
      let w := ∑ i, v i
      have hw : δ w = 0 := by simp [w, map_sum, hz]
      have hw' (j : Index k ν) (hj : j.2.val ≤ d) : π w j = y j := by
        rw [show w = ∑ i, v i from rfl, map_sum, Finset.sum_apply]
        by_cases he : j.2.val = d
        · have e : j = (j.1,s) := Prod.ext rfl (Fin.ext he)
          rw [Finset.sum_eq_single_of_mem j.1 (Finset.mem_univ _)]
          · rw [hv _ j hj, ite_eq_left e, ← e]
          · intro i _ hi
            rw [hv i j hj, ite_eq_right (fun h => hi (congrArg Prod.fst h).symm)]
        · rw [hy j (by omega)]
          apply Finset.sum_eq_zero
          intro i _
          rw [hv i j hj, ite_eq_right (fun h => he (congrArg (fun x => x.2.val) h))]
      obtain ⟨x,hx,hπ⟩ := ih (d+1) (by omega) (y-π w) (by
        intro i hi
        rw [Pi.sub_apply, hw' i (by omega), sub_self])
      exact ⟨x+w, by rw [map_add, hx, hw, add_zero], by rw [map_add, hπ, sub_add_cancel]⟩
  exact aux ν 0 (zero_add _) z (fun _ hi => (Nat.not_lt_zero _ hi).elim)

theorem Pivots.rank [Module.Finite K V] [Module.Finite K U]
    {δ : V →ₗ[K] W} {π : V →ₗ[K] (Index k ν → U)} (h : Pivots δ π) :
    finrank K δ.range + k*ν * finrank K U ≤ finrank K V := by
  let T := δ.rangeRestrict.prod π
  have hs : Function.Surjective T := by
    rintro ⟨⟨_,x,rfl⟩,z⟩
    obtain ⟨w,hw,hz⟩ := h.fill (z-π x)
    refine ⟨w+x, Prod.ext (Subtype.ext ?_) ?_⟩
    · change δ (w+x) = δ x
      rw [map_add, hw, zero_add]
    · change π (w+x) = z
      rw [map_add, hz, sub_add_cancel]
  have hh := LinearMap.finrank_le_finrank_of_surjective hs
  rw [finrank_prod, finrank_pi_fintype] at hh
  simpa only [Finset.sum_const, card_univ, smul_eq_mul, Index, Fintype.card_prod,
    Fintype.card_fin] using hh

end Singmaster.Hermite
