module

public import Wide.FixedWide.Agreement

/-!
# Reciprocal after digit substitution
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Contact Graph Decoder Pair Polarization.Witt MvPolynomial Majority

variable {ι K : Type} {p : ℕ} [Fact p.Prime]

section Shift
variable [CommRing K] [CharP K p]

theorem shift_inverse (u : ι → W p K) (F : Scalar ι K) :
    shift p u (shift p (-u) F) = F := by
  have h : (shift p u).comp (shift p (-u)) = RingHom.id _ := by
    apply ext_coords (p := p) (by simp)
    intro i
    have hc : W.map (shift p u) (W.map C (u i)) = W.map C (u i) := by ext <;> simp
    rw [map_comp_apply, shift_coordinate, map_add, Pi.neg_apply, map_neg, map_neg, hc,
      shift_coordinate, neg_add_cancel_left]
    rfl
  exact DFunLike.congr_fun h F

theorem shifted_weight (u : ι → W p K) {F : Scalar ι K} {d : ℕ}
    (h : Weighted (weight p) d F) : Weighted (weight p) d (shift p u F) := by
  let Wt := weightFiltration K (weight p : ι × Bool → ℕ)
  refine weighted_map h Wt (shift p u) (fun x => ?_) ?_
  · rw [shift_C]
    exact weighted_C _ _
  · rintro ⟨i,b⟩
    cases b
    · rw [show shift p u (X (i,false)) = C (u i).lo + X (i,false) from
        congrArg W.lo (shift_coordinate u i)]
      exact Wt.plus (Wt.mono (weighted_C _ _) (Nat.zero_le _)) (weighted_X _ _ _)
    · rw [show shift p u (X (i,true)) = C (u i).hi + X (i,true) +
          carry p (C (u i).lo) (X (i,false)) from congrArg W.hi (shift_coordinate u i)]
      refine Wt.plus (Wt.plus (Wt.mono (weighted_C _ _) (Nat.zero_le _))
        (weighted_X _ _ _)) ?_
      exact filtered_carry Wt (Wt.mono (weighted_C _ _) (Nat.zero_le _))
        (weighted_X K (weight p) (i,false)) p
end Shift

variable [Field K] [CharP K p]

theorem inverse_code (u : ι → W p K) {F : Scalar ι K}
    (hF : constantCoeff (shift p u F) ≠ 0) (d : ℕ) :
    ∃ G, Weighted (weight p) d G ∧
      shift p u (G * F) - 1 ∈ orderIdeal K (weight p) (d + 1) := by
  have hp (s : ι × Bool) : 0 < weight p s := by
    unfold weight
    split
    · exact (Fact.out : p.Prime).pos
    · exact Nat.zero_lt_one
  obtain ⟨G,hG,he⟩ := inverse_jet hp hF d
  refine ⟨shift p (-u) G,shifted_weight _ hG,?_⟩
  rwa [map_mul, shift_inverse]

end Singmaster.FixedWide
