module

public import Pascal.Cuts.Channel

/-!
# Extracting the packet error

If a decoder vanishes on all nonempty discrepancy sets through the
threshold, its difference from the clean output is exactly the image
of the remaining packet error.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

namespace Bank

open Finset

variable {K Λ σ X Y I V A N : Type*} [Field K] [Fintype σ] [DecidableEq σ]
  (T : Bank K Λ σ X Y I V A N)

def source (l : Λ) (x : σ → X) (i : σ → I) (y : σ → Y) (v : σ → V) : K :=
  ∏ b, T.transport l b (y b) (x b) * T.F (T.input (x b)) (v b) (i b)

def clean (l : Λ) (x : σ → X) (i : σ → I) (y : σ → Y) (v : σ → V) : K :=
  ∏ b, T.good l b (x b) (i b) (y b) (v b)

def by_set (l : Λ) (x : σ → X) (i : σ → I) (y : σ → Y) (S : Finset σ) (v : σ → V) : K :=
  ∏ b, T.entry l b (decide (b ∈ S)) (x b) (i b) (y b) (v b)

variable (l : Λ) (x : σ → X) (i : σ → I) (y : σ → Y)

@[simp] theorem by_set_empty : T.by_set l x i y ∅ = T.clean l x i y := by
  funext v
  simp [by_set, clean, entry]

theorem by_set_sum : T.source l x i y = ∑ S : Finset σ, T.by_set l x i y S := by
  funext v
  rw [Finset.sum_apply]
  have h (b : σ) : T.transport l b (y b) (x b) * T.F (T.input (x b)) (v b) (i b) =
      T.diff l b (x b) (i b) (y b) (v b) + T.good l b (x b) (i b) (y b) (v b) :=
    (sub_add_cancel _ _).symm
  simp only [source, h, Finset.prod_add, powerset_univ, by_set, entry, decide_eq_true_eq,
    Finset.prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]

theorem split_error (t : ℕ) :
    T.source l x i y =
      (∑ S : Finset σ with S.card ≤ t, T.by_set l x i y S) + T.error t l x i y := by
  rw [T.by_set_sum, ← sum_filter_add_sum_filter_not univ (fun S : Finset σ => S.card ≤ t)]
  congr 1
  rw [Finset.sum_subtype _ (p := fun S : Finset σ => t < S.card) (by simp)]
  funext v
  exact Finset.sum_apply v _ _

theorem decode {W : Type*} [AddCommGroup W] [Module K W] (t : ℕ)
    (D : ((σ → V) → K) →ₗ[K] W)
    (h : ∀ S : Finset σ, S.card ≤ t → S.Nonempty → D (T.by_set l x i y S) = 0) :
    D (T.source l x i y) - D (T.clean l x i y) = D (T.error t l x i y) := by
  rw [T.split_error l x i y t, map_add, map_sum, sum_eq_single ∅]
  · rw [T.by_set_empty, add_sub_cancel_left]
  · intro S hS hne
    exact h S (mem_filter.mp hS).2 (nonempty_iff_ne_empty.mpr hne)
  · simp

end Bank
end Singmaster.Cuts

