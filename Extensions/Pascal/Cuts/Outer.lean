module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Simultaneous factorization of two outer cuts

Column lists spanning the two separate outer slices also span their joint
slices. A linear section only on the range of the first column list suffices,
so redundant columns and zero-dimensional intermediate spaces are allowed.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

variable {K X M Y I J : Type*} [Field K]

/-- A matrix with at most r intermediate coordinates, given entrywise. -/
def RankLE (Z : X → Y → K) (r : ℕ) : Prop :=
  ∃ (B : X → Fin r → K) (H : Fin r → Y → K), ∀ x y, Z x y = ∑ i, B x i * H i y

variable [Fintype I] [Fintype J]

/-- The map taking a list of coefficients to its linear combination. -/
def combine (B : X → I → K) : (I → K) →ₗ[K] (X → K) where
  toFun u x := ∑ i, B x i * u i
  map_add' u v := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' k u := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem combine_apply (B : X → I → K) (u : I → K) (x : X) :
    combine B u x = ∑ i, B x i * u i := rfl

theorem coefficients (B : X → I → K) :
    ∃ T : (X → K) →ₗ[K] (I → K), ∀ u, combine B (T (combine B u)) = combine B u := by
  let L := combine B
  obtain ⟨s,hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨t,ht⟩ := s.exists_extend
  refine ⟨t, fun u => ?_⟩
  have h₁ : t (L u) = s (L.rangeRestrict u) := LinearMap.congr_fun ht (L.rangeRestrict u)
  have h₂ : L.rangeRestrict (s (L.rangeRestrict u)) = L.rangeRestrict u :=
    LinearMap.congr_fun hs (L.rangeRestrict u)
  change L (t (L u)) = L u
  rw [h₁]
  exact congrArg Subtype.val h₂

theorem simultaneous (Z : X → M → Y → K)
    (B : X → I → K) (C : Y → J → K) (U : I → M → Y → K) (V : J → M → X → K)
    (hB : ∀ x m y, Z x m y = ∑ i, B x i * U i m y)
    (hC : ∀ x m y, Z x m y = ∑ j, C y j * V j m x) :
    ∃ H : I → M → J → K, ∀ x m y, Z x m y = ∑ i, ∑ j, B x i * H i m j * C y j := by
  obtain ⟨T,hT⟩ := coefficients B
  refine ⟨fun i m j => T (V j m) i, fun x m y => ?_⟩
  have hU : (fun x => Z x m y) = combine B (fun i => U i m y) :=
    funext (fun x => hB x m y)
  have hV : (fun x => Z x m y) = ∑ j, C y j • V j m := by
    ext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hC x m y
  have h := hT (fun i => U i m y)
  rw [← hU, hV, map_sum] at h
  calc
    _ = (∑ j, C y j • V j m) x := congrFun hV x
    _ = combine B (∑ j, T (C y j • V j m)) x := congrFun h.symm x
    _ = _ := by simp [combine_apply, Finset.sum_apply, Finset.mul_sum, mul_comm, mul_left_comm]

theorem RankLE.simultaneous {Z : X → M → Y → K} {r s : ℕ}
    (h₁ : RankLE (fun x (p : M × Y) => Z x p.1 p.2) r)
    (h₂ : RankLE (fun y (p : M × X) => Z p.2 p.1 y) s) :
    ∃ (B : X → Fin r → K) (H : Fin r → M → Fin s → K) (C : Y → Fin s → K),
      ∀ x m y, Z x m y = ∑ i, ∑ j, B x i * H i m j * C y j := by
  obtain ⟨B,U,hB⟩ := h₁
  obtain ⟨C,V,hC⟩ := h₂
  obtain ⟨H,hH⟩ := Cuts.simultaneous Z B C (fun i m y => U i (m,y)) (fun j m x => V j (m,x))
    (fun x m y => hB x (m,y)) (fun x m y => hC y (m,x))
  exact ⟨B,H,C,hH⟩


theorem RankLE.of_subspace {Z : X → Y → K} (S : Submodule K (X → K)) [Module.Finite K S]
    (h : ∀ y, (fun x => Z x y) ∈ S) : RankLE Z (Module.finrank K S) := by
  let b := Module.finBasis K S
  let v (y : Y) : S := ⟨fun x => Z x y, h y⟩
  refine ⟨fun x i => (b i).val x, fun i y => b.repr (v y) i, ?_⟩
  intro x y
  have he := congrArg (fun u : S => u.val x) (b.sum_repr (v y)).symm
  simpa only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm] using he

theorem simultaneous_of_subspaces (Z : X → M → Y → K)
    (S : Submodule K (X → K)) (T : Submodule K (Y → K))
    [Module.Finite K S] [Module.Finite K T]
    (hS : ∀ m y, (fun x => Z x m y) ∈ S) (hT : ∀ x m, Z x m ∈ T) :
    ∃ (B : X → Fin (Module.finrank K S) → K)
      (H : Fin (Module.finrank K S) → M → Fin (Module.finrank K T) → K)
      (C : Y → Fin (Module.finrank K T) → K),
      ∀ x m y, Z x m y = ∑ i, ∑ j, B x i * H i m j * C y j := by
  apply RankLE.simultaneous (Z := Z)
  · exact RankLE.of_subspace S (fun p => hS p.1 p.2)
  · exact RankLE.of_subspace T (fun p => hT p.2 p.1)

end Singmaster.Cuts

