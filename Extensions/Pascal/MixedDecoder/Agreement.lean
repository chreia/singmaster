module

public import Pascal.MixedDecoder.Coordinates

/-!
# Agreement on a mixed product

All eight variables are ordinary Witt slots of the four coordinates.
The relation between the two products survives on the graph of every
integral center in the quotient of weighted order p.
-/

@[expose] public section

noncomputable section
namespace Singmaster.MixedDecoder

open Contact Graph Decoder FixedWide Polarization.Witt MvPolynomial
open Collapse (second map_second)
open Products (P map_P)

variable {K : Type} [Field K] {p M a b c D U : ℕ} [Fact p.Prime] [CharP K p]
    {z : Fin 4 → ℤ} {A B : Jet K}

def Center (M a b c : ℕ) (z : Fin 4 → ℤ) : Prop :=
  z 2 * second a b c (z 0) (z 1) = z 3 * P M (z 0)

theorem Center.cast {R : Type} [CommRing R] (h : Center M a b c z) :
    (z 2 : R) * second a b c (z 0 : R) (z 1 : R) = (z 3 : R) * P M (z 0 : R) := by
  have ht := congrArg (Int.castRingHom R) h
  rw [map_mul,map_second,map_mul,map_P] at ht
  exact ht

theorem eval_pair (h : MixedPair.Paired p M a b c D U A B) (hz : Center M a b c z) :
    wEval (point p z) A = wEval (point p z) B := by
  have hv (i : Fin 4) : W.map (wEval (point p z)) (varW p i : W p (Jet K)) = point p z i := by
    ext <;> simp [wEval, varW]
  apply h.2.2.2
  let φ := wEval (K := K) (point p z)
  change Small (W.map φ (varW p 2) * second a b c (W.map φ (varW p 0)) (W.map φ (varW p 1)) -
    W.map φ (varW p 3) * P M (W.map φ (varW p 0)))
  unfold φ
  rw [hv, hv, hv, hv]
  unfold point
  rw [hz.cast,sub_self]
  exact ⟨zero_pow (Fact.out : p.Prime).ne_zero,rfl⟩

theorem constant_embed (u : Inputs 0 → W p K) (F : Jet K) :
    constantCoeff (shift p u (embed p F)) = wEval (fun i => u (.inr i)) F := by
  let φ : Jet K →+* K := constantCoeff.comp ((shift p u).comp (embed p))
  have hv (i : Fin 4) : W.map φ (varW p i) = (fun i => u (.inr i)) i := by
    have hc (j : Inputs 0) : W.map constantCoeff
        (W.map C (u j) + coordinate p j : W p (DigitPoly 0 K)) = u j := by
      rw [map_add, map_coordinate_constant, add_zero]
      ext <;> simp
    simp only [φ, map_comp_apply, embed_var, shift_coordinate, hc]
  have he : φ = wEval (fun i => u (.inr i)) := by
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

theorem on_jet {R : Type} [CommRing R] [CharP R p] {J : Ideal R} (hJ : J^p = ⊥)
    (hz : Center M a b c z) (φ : Jet K →+* R)
    (hv : ∀ i, W.map φ (varW p i) - z i ∈ jetIdeal J hJ) :
    Collapse.OnGraph p M a b c φ := by
  let ψ := Ideal.Quotient.mk (jetIdeal J hJ)
  have hi (i : Fin 4) : ψ (W.map φ (varW p i)) = (z i : _) := by
    rw [Ideal.Quotient.eq.mpr (hv i),map_intCast]
  change Small (W.map φ (varW p 2) * second a b c (W.map φ (varW p 0)) (W.map φ (varW p 1)) -
    W.map φ (varW p 3) * P M (W.map φ (varW p 0)))
  apply small_mem hJ
  apply Ideal.Quotient.eq.mp
  change ψ _ = ψ _
  rw [map_mul,map_second,map_mul,map_P,hi,hi,hi,hi]
  exact hz.cast

theorem embed_pair (h : MixedPair.Paired p M a b c D U A B) (hz : Center M a b c z) :
    shift p (codeCenter p (input z)) (embed p B) - shift p (codeCenter p (input z)) (embed p A) ∈
      orderIdeal K (weight p) p := by
  let θ : Inputs 0 × Bool → ℕ := weight p
  let I := orderIdeal K θ p
  let ψ := Ideal.Quotient.mk I
  let J := Ideal.map ψ (orderIdeal K θ 1)
  have hJ : J ^ p = ⊥ := digit_nil θ
  let : CharP (DigitPoly 0 K ⧸ I) p := order_charP (Fact.out : p.Prime).pos
  let φ := ψ.comp ((shift p (codeCenter p (input z))).comp (embed p))
  have hφ : Collapse.OnGraph p M a b c φ := by
    apply on_jet hJ hz
    intro i
    simp only [φ, map_comp_apply, embed_var, shift_coordinate, map_add, codeCenter,
      input_apply, map_intCast, add_sub_cancel_left]
    exact ⟨Ideal.mem_map_of_mem ψ (orderIdeal.mem_X K θ (.inr i,false)),
      Ideal.Quotient.eq_zero_iff_mem.mpr (orderIdeal.mem_X K θ (.inr i,true))⟩
  exact Ideal.Quotient.eq.mp (h.2.2.2 φ hφ).symm

theorem embed_amplify (h : MixedPair.Paired p M a b c D U A B) (hz : Center M a b c z)
    (t J : ℕ) :
    shift p (codeCenter p (input z)) (embed p (amplify t J A B)) - shift p (codeCenter p (input z)) (embed p (B ^ t)) ∈
      orderIdeal K (weight p) (J * p + 1) := by
  let I := orderIdeal K (weight p : Inputs 0 × Bool → ℕ) (J*p+1)
  let ψ := Ideal.Quotient.mk I
  have hp : J * p + 1 ≤ (J + 1) * p := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Fact.out : p.Prime).pos _
  have he : (shift p (codeCenter p (input z)) (embed p B) - shift p (codeCenter p (input z)) (embed p A)) ^ (J + 1) ∈ I :=
    orderIdeal.antitone hp (orderIdeal.power _ _ _ (Ideal.pow_mem_pow (embed_pair h hz) _))
  have hφ := map_amplify (ψ.comp ((shift p (codeCenter p (input z))).comp (embed p))) (r := J) t (A := A) (B := B)
  rw [map_pow, map_pow]
  apply Ideal.Quotient.eq.mp
  rw [map_pow]
  apply hφ
  simp only [RingHom.comp_apply, ← map_sub ψ, ← map_pow ψ]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr he

end Singmaster.MixedDecoder
