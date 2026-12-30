module

public import Wide.FixedWide.Statement

/-!
# Substituting the short coordinate in the Witt ring
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Contact Graph Decoder Pair Polarization.Witt MvPolynomial

variable {K R : Type} [CommRing K] [CommRing R] {p a : ℕ}

theorem map_unpack (φ : K →+* R) (z : Inputs a → K) (i : Fin 4) :
    φ (unpack z i) = unpack (fun j => φ (z j)) i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp [unpack, combine]

theorem unpack_congruent (I : Ideal R) (z w : Inputs a → R)
    (hz : ∀ j, z j - w j ∈ I) (i : Fin 4) :
    unpack z i - unpack w i ∈ I := by
  apply Ideal.Quotient.eq.mp
  rw [map_unpack, map_unpack]
  exact congrArg (fun y => unpack y i) (funext fun j => Ideal.Quotient.eq.mpr (hz j))

variable [Fact p.Prime] [CharP K p]

def substitute (p a : ℕ) [Fact p.Prime] [CharP K p] :
    Jet K →+* DigitPoly a K :=
  eval₂Hom C (coordinates (unpack (coordinate p)))

@[simp] theorem substitute_C (z : K) :
    substitute p a (C z) = C z := eval₂Hom_C _ _ _

theorem substitute_var (i : Fin 4) :
    W.map (substitute p a) (varW p i : W p (Jet K)) = unpack (coordinate p) i := by
  ext <;> simp [varW, substitute]

theorem shift_var (u : Inputs a → W p K) (i : Fin 4) :
    W.map ((shift p u).comp (substitute p a)) (varW p i) =
      unpack (fun j => W.map C (u j) + coordinate p j) i := by
  simp only [map_comp_apply, substitute_var, map_unpack, shift_coordinate]

theorem constant_substitution (u : Inputs a → W p K) (F : Jet K) :
    constantCoeff (shift p u (substitute p a F)) = wEval (unpack u) F := by
  let φ : Jet K →+* K := constantCoeff.comp ((shift p u).comp (substitute p a))
  have hv (i : Fin 4) : W.map φ (varW p i) = unpack u i := by
    have hc (j : Inputs a) : W.map constantCoeff
        (W.map C (u j) + coordinate p j : W p (DigitPoly a K)) = u j := by
      rw [map_add, map_coordinate_constant, add_zero]
      ext <;> simp
    simp only [φ, map_comp_apply, substitute_var, map_unpack, shift_coordinate, hc]
  have he : φ = wEval (unpack u) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [φ, wEval]
    · intro s
      rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rw [wEval, eval₂Hom_X', coordinates_base]
        exact congrArg W.lo (hv i)
      · rw [wEval, eval₂Hom_X', coordinates_top]
        exact congrArg W.hi (hv i)
  exact DFunLike.congr_fun he F

theorem centered_unpack {x t M k : ℕ} (F : Family x t M k a) (i : Fin x × Fin 1) :
    Centered M k (unpack (codeCenter p (K := K) (F.input i))) := by
  unfold codeCenter
  rw [F.unpack_input]
  exact (F.first i.1).cross_mul F.second

end Singmaster.FixedWide
