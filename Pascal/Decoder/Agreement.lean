module

public import Pascal.Decoder.Coordinates
public import Pascal.Decoder.Power
public import Pascal.Pair.Atoms
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Agreement on an increment jet

At a center satisfying the product equality, reducing modulo the terms
of weight at least p leaves an ideal of base increments with p-th power
zero. Agreement on the graph therefore gives order p for the difference.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Graph Pair MvPolynomial

variable {K : Type} [CommRing K] {p m n D U : ℕ} [Fact p.Prime] [CharP K p]

def Centered (m n : ℕ) (a : Fin 4 → W p K) : Prop :=
  a 2 * Products.P n (a 1) = a 3 * Products.P m (a 0)

variable {a : Fin 4 → W p K} {A B : Jet K}

theorem wEval_graph (ha : Centered m n a) : OnGraph p m n (wEval a) := by
  have hv (i : Fin 4) : W.map (wEval a) (varW p i) = a i := by
    ext <;> simp [wEval, varW]
  change Small (W.map (wEval a) (varW p 2) * Products.P n (W.map (wEval a) (varW p 1)) -
    W.map (wEval a) (varW p 3) * Products.P m (W.map (wEval a) (varW p 0)))
  rw [hv, hv, hv, hv, ha, sub_self]
  exact ⟨zero_pow (Fact.out : p.Prime).ne_zero, rfl⟩

theorem wEval_pair (h : Paired p m n D U A B) (ha : Centered m n a) :
    wEval a A = wEval a B := h.2.2.2 (wEval a) (wEval_graph ha)

omit [Fact p.Prime] in
/-- The bounded jet inherits characteristic p since its constants survive. -/
theorem order_charP {σ : Type*} {θ : σ → ℕ} {d : ℕ} (hd : 0 < d) :
    CharP (MvPolynomial σ K ⧸ orderIdeal K θ d) p := by
  refine CharP.quotient' p _ fun r hr => ?_
  have he : constantCoeff (r : MvPolynomial σ K) = 0 := by
    by_contra h
    have hb := hr 0 (mem_support_iff.mpr h)
    simp only [indexWeight, Finsupp.sum_zero_index] at hb
    exact hd.not_ge hb
  rw [map_natCast] at he
  rw [← map_natCast (C : K →+* MvPolynomial σ K), he, map_zero]

omit [Fact p.Prime] [CharP K p] in
theorem order_nil (θ : Increment → ℕ) :
    (Ideal.map (Ideal.Quotient.mk (orderIdeal K θ p)) (orderIdeal K θ 1)) ^ p = ⊥ := by
  rw [← Ideal.map_pow]
  have he : (orderIdeal K θ 1) ^ p ≤ orderIdeal K θ p := by
    simpa using orderIdeal.power (K := K) θ 1 p
  exact bot_unique ((Ideal.map_mono he).trans_eq (Ideal.map_quotient_self _))

theorem wShift_pair (h : Paired p m n D U A B) (ha : Centered m n a) :
    wShift a B - wShift a A ∈ orderIdeal K (incrementWeight p) p := by
  let θ := incrementWeight p
  let I := orderIdeal K θ p
  let ψ := Ideal.Quotient.mk I
  let J := Ideal.map ψ (orderIdeal K θ 1)
  have hJ : J ^ p = ⊥ := order_nil θ
  let : CharP (Jet K ⧸ I) p := order_charP (Fact.out : p.Prime).pos
  let φ := ψ.comp (wShift a)
  let z (i : Fin 4) := W.map ψ (W.map C (a i))
  have hz : z 2 * Products.P n (z 1) = z 3 * Products.P m (z 0) := by
    unfold Centered at ha
    simp only [z, ← Products.map_P, ← map_mul, ha]
  have hv (i : Fin 4) : W.map φ (varW p i) - z i ∈ jetIdeal J hJ := by
    have hv' : W.map φ (varW p i) = W.map ψ (W.map (wShift a) (varW p i)) := rfl
    rw [hv', wShift_varW, map_add]
    change z i + W.map ψ (varW p i) - z i ∈ _
    rw [add_sub_cancel_left]
    constructor
    · exact Ideal.mem_map_of_mem ψ (by rw [← weight_base p i]; exact orderIdeal.mem_X _ _ _)
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (by change (X (topSlot i) : Jet K) ∈ orderIdeal K (incrementWeight p) p
            exact orderIdeal.antitone (weight_top p i).ge (orderIdeal.mem_X _ _ _))
  have hg : OnGraph p m n φ := graph_center hJ hz (hv 0) (hv 1) (hv 2) (hv 3)
  exact Ideal.Quotient.eq.mp (h.2.2.2 φ hg).symm

/-- The retained order J already suffices for Witt weight Jp. -/
theorem wShift_amplify (h : Paired p m n D U A B) (ha : Centered m n a) (t J : ℕ) :
    wShift a (amplify t J A B) - wShift a (B ^ t) ∈
      orderIdeal K (incrementWeight p) (J * p + 1) := by
  let ψ := Ideal.Quotient.mk (orderIdeal K (incrementWeight p) (J * p + 1))
  have hp : J * p + 1 ≤ (J + 1) * p := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Fact.out : p.Prime).pos _
  have he : (wShift a B - wShift a A) ^ (J + 1) ∈
      orderIdeal K (incrementWeight p) (J * p + 1) :=
    orderIdeal.antitone hp (orderIdeal.power _ _ _ (Ideal.pow_mem_pow (wShift_pair h ha) _))
  have hφ := map_amplify (ψ.comp (wShift a)) (r := J) t (A := A) (B := B)
  rw [map_pow]
  apply Ideal.Quotient.eq.mp
  rw [map_pow]
  apply hφ
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr he

end Singmaster.Decoder
