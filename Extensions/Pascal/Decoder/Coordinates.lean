module

public import Pascal.Decoder.Inverse
public import Pascal.Decoder.Factors
public import Pascal.Graph.Ambient
import Mathlib.Tactic.FinCases

/-!
# Four independent Witt coordinates

The left and right copies of the four slots encode the two original
coordinates and the two quotient coordinates. Translation is an automorphism
which preserves the weights 1 and p.
-/

@[expose] public section

namespace Singmaster.Decoder

open Majority Contact Graph Slot MvPolynomial

variable {p : ℕ} {K R : Type*} [CommRing K]

def baseSlot : Fin 4 → Increment := ![.inl x, .inl y, .inr x, .inr y]

def topSlot : Fin 4 → Increment := ![.inl z, .inl w, .inr z, .inr w]

theorem slot_cases (s : Increment) :
    (∃ i, s = baseSlot i) ∨ (∃ i, s = topSlot i) := by
  rcases s with s | s <;> cases s
  · exact .inl ⟨0, rfl⟩
  · exact .inl ⟨1, rfl⟩
  · exact .inr ⟨0, rfl⟩
  · exact .inr ⟨1, rfl⟩
  · exact .inl ⟨2, rfl⟩
  · exact .inl ⟨3, rfl⟩
  · exact .inr ⟨2, rfl⟩
  · exact .inr ⟨3, rfl⟩

@[simp] theorem weight_base (p : ℕ) (i : Fin 4) : incrementWeight p (baseSlot i) = 1 := by
  fin_cases i <;> rfl

@[simp] theorem weight_top (p : ℕ) (i : Fin 4) : incrementWeight p (topSlot i) = p := by
  fin_cases i <;> rfl

theorem weight_pos (hp : 0 < p) (s : Increment) : 0 < incrementWeight p s := by
  rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> simp [hp]

/-- The four free pairs in the jet ring. -/
noncomputable def varW (p : ℕ) (i : Fin 4) : W p (Jet K) := ⟨X (baseSlot i), X (topSlot i)⟩

def coordinates (a : Fin 4 → W p R) : Increment → R :=
  Sum.elim (rows (a 0) (a 1)) (rows (a 2) (a 3))

@[simp] theorem coordinates_base (a : Fin 4 → W p R) (i : Fin 4) :
    coordinates a (baseSlot i) = (a i).lo := by fin_cases i <;> rfl

@[simp] theorem coordinates_top (a : Fin 4 → W p R) (i : Fin 4) :
    coordinates a (topSlot i) = (a i).hi := by fin_cases i <;> rfl

noncomputable def wEval (a : Fin 4 → W p K) : Jet K →+* K := eval₂Hom (RingHom.id K) (coordinates a)

variable [Fact p.Prime] [CharP K p]

/-- Translation by the four given center coordinates. -/
noncomputable def wShift (a : Fin 4 → W p K) : Jet K →+* Jet K :=
  eval₂Hom C (coordinates fun i => W.map C (a i) + varW p i)

@[simp] theorem wShift_C (a : Fin 4 → W p K) (u : K) : wShift a (C u) = C u := by
  rw [wShift, eval₂Hom_C]

theorem wShift_base (a : Fin 4 → W p K) (i : Fin 4) :
    wShift a (X (baseSlot i)) = C (a i).lo + X (baseSlot i) := by
  rw [wShift, eval₂Hom_X', coordinates_base]
  rfl

theorem wShift_top (a : Fin 4 → W p K) (i : Fin 4) :
    wShift a (X (topSlot i)) =
      C (a i).hi + X (topSlot i) + carry p (C (a i).lo) (X (baseSlot i)) := by
  rw [wShift, eval₂Hom_X', coordinates_top]
  rfl

theorem wShift_varW (a : Fin 4 → W p K) (i : Fin 4) :
    W.map (wShift a) (varW p i) = W.map C (a i) + varW p i :=
  W.ext (wShift_base a i) (wShift_top a i)

theorem wEval_constant (a : Fin 4 → W p K) (f : Jet K) :
    constantCoeff (wShift a f) = wEval a f := by
  have he : constantCoeff.comp (wShift a) = wEval a := by
    apply MvPolynomial.ringHom_ext
    · intro u
      simp [wEval]
    · intro s
      rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · simp [wEval, wShift_base]
      · simp [wEval, wShift_top, map_carry, carry_right_zero]
  exact DFunLike.congr_fun he f

theorem wShift_inverse (a : Fin 4 → W p K) (f : Jet K) : wShift a (wShift (-a) f) = f := by
  have hv (i : Fin 4) : W.map (wShift a) (W.map C ((-a) i) + varW p i) = varW p i := by
    have hc : W.map (wShift a) (W.map C (a i)) = W.map C (a i) := by ext <;> simp
    rw [Pi.neg_apply, map_neg, map_add, map_neg, hc, wShift_varW, neg_add_cancel_left]
  have he : (wShift a).comp (wShift (-a)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro u
      simp
    · intro s
      rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rw [RingHom.comp_apply, wShift_base]
        exact congrArg W.lo (hv i)
      · rw [RingHom.comp_apply, wShift_top]
        exact congrArg W.hi (hv i)
  exact DFunLike.congr_fun he f

omit [Fact p.Prime] [CharP K p] in
theorem filtered_carry (F : Filtration K) {a b : K}
    (ha : F.bound 1 a) (hb : F.bound 1 b) (p : ℕ) : F.bound p (carry p a b) := by
  rw [carry, ← zero_sub]
  refine F.minus (F.zero _) (F.sum fun i hi => ?_)
  have hip : i ≤ p := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  refine F.mono (F.times (F.times (F.power ha i) (F.power hb (p - i))) (F.nat _)) ?_
  simp [Nat.add_sub_of_le hip]

theorem wShift_weighted (a : Fin 4 → W p K) {f : Jet K} {d : ℕ}
    (h : Weighted (incrementWeight p) d f) : Weighted (incrementWeight p) d (wShift a f) := by
  let F := weightFiltration K (incrementWeight p)
  apply weighted_map h F
  · intro u
    rw [wShift_C]
    exact weighted_C _ _
  · intro s
    rcases slot_cases s with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [wShift_base]
      exact F.plus (F.mono (weighted_C _ _) (Nat.zero_le _)) (weighted_X _ _ _)
    · rw [wShift_top]
      refine F.plus (F.plus (F.mono (weighted_C _ _) (Nat.zero_le _)) (weighted_X _ _ _)) ?_
      rw [weight_top]
      exact filtered_carry F (F.mono (weighted_C _ _) (Nat.zero_le _))
        (by rw [← weight_base p i]; exact weighted_X _ _ _) _

/-- A reciprocal in the Witt variables, expressed in the original
coordinates. The same multiplier works throughout the product jet. -/
theorem wShift_inverse_jet {L : Type*} [Field L] [CharP L p]
    (a : Fin 4 → W p L) {f : Jet L} (hf : wEval a f ≠ 0) (d : ℕ) :
    ∃ g : Jet L, Weighted (incrementWeight p) d g ∧
      wShift a (g * f) - 1 ∈ orderIdeal L (incrementWeight p) (d + 1) := by
  obtain ⟨g, hg, hv⟩ := inverse_jet (weight_pos (Fact.out : p.Prime).pos)
    (show constantCoeff (wShift a f) ≠ 0 by rwa [wEval_constant]) d
  refine ⟨wShift (-a) g, wShift_weighted _ hg, ?_⟩
  rwa [map_mul, wShift_inverse]

end Singmaster.Decoder
