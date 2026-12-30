module

public import Wide.FixedWide.Substitution

/-!
# Agreement with a nonlinear Witt center

The ideal of Witt vectors with zero upper coordinate and nilpotent
base absorbs every polynomial increment in the digit variables.
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Contact Graph Decoder Pair Polarization.Witt MvPolynomial

variable {K : Type} [CommRing K] {p a M k D U : ℕ}
    [Fact p.Prime] [CharP K p] {u : Inputs a → W p K} {A B : Jet K}

omit [Fact p.Prime] [CharP K p] in
theorem digit_nil (θ : Inputs a × Bool → ℕ) :
    (Ideal.map (Ideal.Quotient.mk (orderIdeal K θ p)) (orderIdeal K θ 1)) ^ p = ⊥ := by
  rw [← Ideal.map_pow]
  have he : (orderIdeal K θ 1) ^ p ≤ orderIdeal K θ p := by
    simpa using orderIdeal.power (K := K) θ 1 p
  exact bot_unique ((Ideal.map_mono he).trans_eq (Ideal.map_quotient_self _))

theorem substitute_pair (h : Paired p M k D U A B) (ha : Centered M k (unpack u)) :
    shift p u (substitute p a B) - shift p u (substitute p a A) ∈ orderIdeal K (weight p) p := by
  let θ : Inputs a × Bool → ℕ := weight p
  let I := orderIdeal K θ p
  let ψ := Ideal.Quotient.mk I
  let J := Ideal.map ψ (orderIdeal K θ 1)
  have hJ : J ^ p = ⊥ := digit_nil θ
  let : CharP (DigitPoly a K ⧸ I) p := order_charP (Fact.out : p.Prime).pos
  let φ := ψ.comp ((shift p u).comp (substitute p a))
  let z (i : Fin 4) := W.map ψ (W.map C (unpack u i))
  have hz : z 2 * Products.P k (z 1) = z 3 * Products.P M (z 0) := by
    unfold Centered at ha
    simp only [z, ← Products.map_P, ← map_mul, ha]
  have hv (i : Fin 4) : W.map φ (varW p i) - z i ∈ jetIdeal J hJ := by
    rw [show W.map φ (varW p i) =
      W.map ψ (W.map ((shift p u).comp (substitute p a)) (varW p i)) from rfl, shift_var]
    simp only [z, map_unpack]
    apply unpack_congruent
    intro j
    rw [map_add, add_sub_cancel_left]
    exact ⟨Ideal.mem_map_of_mem ψ (orderIdeal.mem_X K θ (j,false)),
      Ideal.Quotient.eq_zero_iff_mem.mpr (orderIdeal.mem_X K θ (j,true))⟩
  have hg : OnGraph p M k φ := graph_center hJ hz (hv 0) (hv 1) (hv 2) (hv 3)
  exact Ideal.Quotient.eq.mp (h.2.2.2 φ hg).symm

theorem substitute_amplify (h : Paired p M k D U A B) (ha : Centered M k (unpack u))
    (t J : ℕ) :
    shift p u (substitute p a (amplify t J A B)) - shift p u (substitute p a (B ^ t)) ∈
      orderIdeal K (weight p) (J * p + 1) := by
  let I := orderIdeal K (weight p : Inputs a × Bool → ℕ) (J*p+1)
  let ψ := Ideal.Quotient.mk I
  have hp : J * p + 1 ≤ (J + 1) * p := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Fact.out : p.Prime).pos _
  have he : (shift p u (substitute p a B) - shift p u (substitute p a A)) ^ (J + 1) ∈ I :=
    orderIdeal.antitone hp (orderIdeal.power _ _ _ (Ideal.pow_mem_pow (substitute_pair h ha) _))
  have hφ := map_amplify (ψ.comp ((shift p u).comp (substitute p a))) (r := J) t (A := A) (B := B)
  rw [map_pow, map_pow]
  apply Ideal.Quotient.eq.mp
  rw [map_pow]
  apply hφ
  simp only [RingHom.comp_apply, ← map_sub ψ, ← map_pow ψ]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr he

end Singmaster.FixedWide
