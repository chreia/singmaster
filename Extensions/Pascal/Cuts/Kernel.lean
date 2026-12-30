module

public import Pascal.Cuts.Channel

/-!
# Compression from a common kernel

The common input quotient over all centers supplies one matrix
factorization. Its output index retains the center as well as the
uncompressed row coordinates.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

variable {K X Y Λ : Type*} [Field K]

theorem RankLE.of_linear {Z : X → Y → K} {M : Type*}
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    (e : X → M) (φ : M →ₗ[K] (Y → K)) (h : ∀ x y, Z x y = φ (e x) y) :
    RankLE Z (Module.finrank K M) := by
  have hh : RankLE (fun y x => Z x y) (Module.finrank K φ.range) := by
    apply RankLE.of_subspace φ.range
    intro x
    exact ⟨e x, funext (fun y => (h _ _).symm)⟩
  exact hh.transpose.mono φ.finrank_range_le

variable [Fintype X]

/-- The map on input coordinates of a matrix whose first argument is the input. -/
def rowMap (Z : X → Y → K) : (X → K) →ₗ[K] (Y → K) := combine fun y x => Z x y

theorem rowMap_apply (Z : X → Y → K) (v : X → K) (y : Y) :
    rowMap Z v y = ∑ x, Z x y * v x := rfl

theorem rowMap_single [DecidableEq X] (Z : X → Y → K) (x : X) (y : Y) :
    rowMap Z (Pi.single x 1) y = Z x y := by
  simp [rowMap_apply, Pi.single_apply]

theorem RankLE.of_range (Z : X → Y → K) :
    RankLE Z (Module.finrank K (rowMap Z).range) := by
  classical
  have h : RankLE (fun y x => Z x y) (Module.finrank K (rowMap Z).range) := by
    apply RankLE.of_subspace (rowMap Z).range
    intro x
    exact ⟨Pi.single x 1, funext (rowMap_single Z x)⟩
  exact h.transpose

theorem RankLE.of_kernel {Z : X → Y → K} (W : Submodule K (X → K))
    (hw : W ≤ (rowMap Z).ker) : RankLE Z (Module.finrank K ((X → K) ⧸ W)) := by
  classical
  apply RankLE.of_linear (fun x => W.mkQ (Pi.single x 1)) (W.liftQ (rowMap Z) hw)
  intro x y
  exact (rowMap_single Z x y).symm

theorem RankLE.of_common_kernel {Z : Λ → X → Y → K} (W : Submodule K (X → K))
    (hw : ∀ l, W ≤ (rowMap (Z l)).ker) :
    RankLE (fun x (q : Λ × Y) => Z q.1 x q.2) (Module.finrank K ((X → K) ⧸ W)) := by
  apply RankLE.of_kernel W
  intro a ha
  apply LinearMap.mem_ker.mpr
  ext q
  exact congrFun (LinearMap.mem_ker.mp (hw q.1 ha)) q.2

namespace Bank

variable {σ I V A N : Type*} [Fintype I] {T : Bank K Λ σ X Y I V A N}
  {r s : ℕ}

def repairOfKernels (E E' : Λ → σ → X → I → Y → V → K)
    (hsplit : ∀ l b x i y v, T.diff l b x i y v = E l b x i y v + E' l b x i y v)
    (W : σ → Submodule K ((X × I) → K))
    (hW : ∀ b, Module.finrank K (((X × I) → K) ⧸ W b) ≤ r)
    (hc : ∀ l b, W b ≤ (rowMap (fun (xi : X × I) (yv : Y × V) =>
      E l b xi.1 xi.2 yv.1 yv.2)).ker)
    (hi : ∀ l b, Module.finrank K (rowMap (fun (xi : X × I) (yv : Y × V) =>
      E' l b xi.1 xi.2 yv.1 yv.2)).range ≤ s) : T.Repair r s where
  common := E
  individual := E'
  split := hsplit
  shared b := (RankLE.of_common_kernel
    (Z := fun l (xi : X × I) (yv : Y × V) => E l b xi.1 xi.2 yv.1 yv.2)
    (W b) (fun l => hc l b)).mono (hW b)
  separate l b := (RankLE.of_range _).mono (hi l b)

end Bank

end Singmaster.Cuts

