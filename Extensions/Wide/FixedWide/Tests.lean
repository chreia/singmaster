module

public import Wide.FixedWide.Reduction

/-!
# Comparing ordinary coefficients along the coded centers
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Graph Decoder Majority Polarization.Witt MvPolynomial

variable {K : Type} [CommRing K] {p a J : ℕ}

abbrev Words (K : Type) [CommRing K] (p a J : ℕ) :=
  DigitPoly a K ⧸ orderIdeal K (weight p : Inputs a × Bool → ℕ) (J*p+1)

def quotient (K : Type) [CommRing K] (p a J : ℕ) :
    DigitPoly a K →+* Words K p a J := Ideal.Quotient.mk _

def constants (K : Type) [CommRing K] (p a J : ℕ) :
    DigitPoly a K →+* OrdinaryJet (Words K p a J) J :=
  ((oCut _ J).comp C).comp (quotient K p a J)

theorem quotient_nil (K : Type) [CommRing K] (p a J : ℕ) (hp : 0 < p) :
    (Ideal.map (quotient K p a J) (orderIdeal K (weight p) p))^(J+1) = ⊥ := by
  rw [← Ideal.map_pow]
  have hd : J*p+1 ≤ (J+1)*p := by rw [Nat.succ_mul]; omega
  have he : (orderIdeal K (weight p : Inputs a × Bool → ℕ) p)^(J+1) ≤
      orderIdeal K (weight p) (J*p+1) :=
    (orderIdeal.power _ _ _).trans (orderIdeal.antitone hd)
  exact bot_unique ((Ideal.map_mono he).trans_eq (Ideal.map_quotient_self _))

variable [Fact p.Prime] [CharP K p]

def probe (K : Type) [CommRing K] (p J : ℕ) [Fact p.Prime] [CharP K p] (z : Inputs a → ℤ) :
    Mixed a K →+* OrdinaryJet (Words K p a J) J :=
  (oCut _ J).comp ((map ((quotient K p a J).comp (shift p (codeCenter p z)))).comp
    (Products.shift (ordinaryCenter z)))

variable (z : Inputs a → ℤ)

theorem probe_agrees {F G : Mixed a K} :
    probe K p J z F = probe K p J z G ↔ Agrees p J z F G := by
  simp only [probe, RingHom.comp_apply, oCut_eq, coeff_map, quotient, Ideal.Quotient.eq,
    Agrees, testCoeff, map_sub, coeff_sub]

theorem probe_constant (f : DigitPoly a K) :
    probe K p J z (C f) = constants K p a J (shift p (codeCenter p z) f) := by
  rw [probe,RingHom.comp_apply,RingHom.comp_apply,Products.shift_C,map_C]
  rfl

theorem probe_variable (i : Fin 4) :
    probe K p J z (X i) =
      oCut _ J (X i) + constants K p a J (z (.inr i)) := by
  rw [probe,RingHom.comp_apply,RingHom.comp_apply,Products.shift_X,map_add,map_X,map_C,
    map_add,ordinaryCenter,RingHom.comp_apply]
  simp only [constants,map_intCast]

theorem shift_base (i : Fin 4) :
    shift p (codeCenter p z) (X (.inr i,false) : DigitPoly a K) =
      (z (.inr i) : DigitPoly a K) + X (.inr i,false) := by
  have h := congrArg W.lo (shift_coordinate (K := K) (codeCenter p z) (.inr i))
  have he : ((z (.inr i) : W p K)).lo = (z (.inr i) : K) := map_intCast W.base _
  change shift p (codeCenter p z) (X (.inr i,false) : DigitPoly a K) =
    C ((z (.inr i) : W p K)).lo + X (.inr i,false) at h
  rwa [he,map_intCast] at h

theorem probe_diagonal (i : Fin 4) :
    probe K p J z ((C (X (.inr i,false))) ^ p - X i) =
      constants K p a J (X (.inr i,false) ^ p) - oCut _ J (X i) := by
  have h : (z (.inr i) : DigitPoly a K)^p = (z (.inr i) : DigitPoly a K) :=
    map_intCast (frobenius (DigitPoly a K) p) _
  rw [map_sub, map_pow, probe_constant, shift_base, probe_variable,
    ← map_pow, add_pow_char, h, map_add, add_comm (oCut _ J (X i)),
    add_sub_add_left_eq_sub]

theorem probe_ideal :
    ∀ g ∈ (ideal K p a)^(2*J+1), probe K p J z g = 0 := by
  let φ : Words K p a J →+* OrdinaryJet (Words K p a J) J := (oCut _ J).comp C
  have hw := map_nil φ (quotient_nil K p a J (Fact.out : p.Prime).pos)
  rw [Ideal.map_map] at hw
  have ho := oCut_nil (Words K p a J) J
  unfold ideal
  apply span_nil hw ho
  rintro _ ⟨i,rfl⟩
  rw [probe_diagonal]
  apply Ideal.sub_mem
  · apply (le_sup_left : Ideal.map (φ.comp (quotient K p a J))
      (orderIdeal K (weight p) p) ≤ _)
    apply Ideal.mem_map_of_mem
    have hx : (X (.inr i,false) : DigitPoly a K) ∈ orderIdeal K (weight p) 1 := by
      simpa [weight] using orderIdeal.mem_X K (weight p : Inputs a × Bool → ℕ) (.inr i,false)
    simpa only [Nat.mul_one] using
      orderIdeal.power (weight p) 1 p (Ideal.pow_mem_pow hx p)
  · apply (le_sup_right : Ideal.map (oCut (Words K p a J) J)
      (orderIdeal _ (fun _ : Fin 4 => 1) 1) ≤ _)
    exact Ideal.mem_map_of_mem _ (orderIdeal.mem_X _ _ _)

theorem probe_replace {f g : Mixed a K} (h : f-g ∈ (ideal K p a)^(2*J+1)) :
    probe K p J z g = probe K p J z f := by
  have h' := probe_ideal z _ h
  rwa [map_sub,sub_eq_zero,eq_comm] at h'

theorem probe_zero {f : DigitPoly a K}
    (h : shift p (codeCenter p z) f ∈ orderIdeal K (weight p) (J*p+1)) :
    probe K p J z (C f) = 0 := by
  have h' : quotient K p a J (shift p (codeCenter p z) f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [probe_constant, constants, RingHom.comp_apply, h', map_zero]

theorem probe_match {f g : DigitPoly a K}
    (h : shift p (codeCenter p z) f - shift p (codeCenter p z) g ∈
      orderIdeal K (weight p) (J*p+1)) :
    probe K p J z (C f) = probe K p J z (C g) := by
  rw [← map_sub] at h
  have h' := probe_zero z h
  rwa [map_sub,map_sub,sub_eq_zero] at h'

theorem probe_unit {f : DigitPoly a K}
    (h : shift p (codeCenter p z) f - 1 ∈ orderIdeal K (weight p) (J*p+1)) :
    probe K p J z (C f) = 1 := by
  have h' : probe K p J z (C f) = probe K p J z (C 1) :=
    probe_match z (by rwa [map_one])
  rwa [map_one,map_one] at h'

end Singmaster.FixedWide
