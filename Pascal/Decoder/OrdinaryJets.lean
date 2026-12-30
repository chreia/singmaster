module

public import Pascal.Decoder.WittJets
public import Pascal.Products.Transport

/-!
# The ordinary jet and the two nilpotent ideals
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Graph MvPolynomial

variable {K R ι : Type*} [CommRing K] [CommRing R] [DecidableEq ι]
variable {p J : ℕ} {j : ι} {bad : Finset ι}

/-- A quotient by the ordinary monomials above total degree J. -/
abbrev OrdinaryJet (K : Type*) [CommRing K] (J : ℕ) :=
  MvPolynomial (Fin 4) K ⧸ orderIdeal K (fun _ : Fin 4 => 1) (J + 1)

noncomputable def oCut (K : Type*) [CommRing K] (J : ℕ) :
    MvPolynomial (Fin 4) K →+* OrdinaryJet K J :=
  Ideal.Quotient.mk _

theorem index_ordinary (i : Products.Exp4) :
    indexWeight (fun _ => 1) i = i.degree := by
  simp [indexWeight, Finsupp.sum, Finsupp.degree_apply]

theorem oCut_eq {f g : MvPolynomial (Fin 4) K} :
    oCut K J f = oCut K J g ↔ ∀ i : Products.Jet J, f.coeff i.1 = g.coeff i.1 := by
  rw [oCut, Ideal.Quotient.eq, orderIdeal.mem]
  constructor
  · intro h i
    apply sub_eq_zero.mp
    rw [← coeff_sub]
    by_contra hne
    have hh := h i.1 (mem_support_iff.mpr hne)
    rw [index_ordinary] at hh
    exact i.2.not_gt hh
  · intro h i hi
    rw [index_ordinary]
    by_contra! hle
    apply mem_support_iff.mp hi
    rw [coeff_sub, h ⟨i, Nat.lt_succ_iff.mp hle⟩, sub_self]

/-- A sum of two ideals killed at order J+1 is killed at order 2J+1. -/
theorem nil_sum {I H : Ideal R} (hi : I ^ (J + 1) = ⊥) (hh : H ^ (J + 1) = ⊥) :
    (I ⊔ H) ^ (2 * J + 1) = ⊥ := by
  rw [← Ideal.add_eq_sup, add_pow, ← Ideal.zero_eq_bot]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : J + 1 ≤ i
  · have h₁ : I ^ i = 0 := bot_unique ((Ideal.pow_le_pow_right h).trans_eq hi)
    rw [h₁, zero_mul, zero_mul]
  · have h₂ : H ^ (2 * J + 1 - i) = 0 :=
      bot_unique ((Ideal.pow_le_pow_right (show J + 1 ≤ 2 * J + 1 - i by omega)).trans_eq hh)
    rw [h₂, mul_zero, zero_mul]

theorem map_nil {I : Ideal R} (φ : R →+* K) (hi : I ^ (J + 1) = ⊥) :
    (Ideal.map φ I) ^ (J + 1) = ⊥ := by
  rw [← Ideal.map_pow, hi, Ideal.map_bot]

theorem oCut_nil (K : Type*) [CommRing K] (J : ℕ) :
    (Ideal.map (oCut K J) (orderIdeal K (fun _ : Fin 4 => 1) 1)) ^ (J + 1) = ⊥ := by
  rw [← Ideal.map_pow]
  have he : (orderIdeal K (fun _ : Fin 4 => 1) 1) ^ (J + 1) ≤
      orderIdeal K (fun _ : Fin 4 => 1) (J + 1) := by
    simpa using orderIdeal.power (K := K) (fun _ : Fin 4 => 1) 1 (J + 1)
  exact bot_unique ((Ideal.map_mono he).trans_eq (Ideal.map_quotient_self _))

theorem cut_nil (K : Type*) [CommRing K] (p J : ℕ) (hp : 0 < p) (hj : j ∉ bad) :
    (Ideal.map (cut K p J bad) (orderIdeal K (localWeight p j) p)) ^ (J + 1) = ⊥ := by
  rw [← Ideal.map_pow]
  have hd : J * p + 1 ≤ (J + 1) * p := by rw [Nat.succ_mul]; omega
  have he : (orderIdeal K (localWeight p j) p) ^ (J + 1) ≤ badTerms K p J bad :=
    ((orderIdeal.power _ _ _).trans (orderIdeal.antitone hd)).trans (in_good K p J hj)
  exact bot_unique ((Ideal.map_mono he).trans_eq (Ideal.map_quotient_self _))

/-- The two nilpotent ideals handle the two summands of each diagonal
generator, with no dependence on the size of the family of generators. -/
theorem span_nil {I H : Ideal K} (hi : I ^ (J + 1) = ⊥) (hh : H ^ (J + 1) = ⊥)
    {A : Set R} (φ : R →+* K) (hφ : ∀ a ∈ A, φ a ∈ I ⊔ H) :
    ∀ f ∈ (Ideal.span A) ^ (2 * J + 1), φ f = 0 := by
  have he : Ideal.map φ (Ideal.span A) ≤ I ⊔ H :=
    Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr hφ)
  have hnil : Ideal.map φ (Ideal.span A ^ (2 * J + 1)) ≤ ⊥ := by
    rw [Ideal.map_pow]
    exact (pow_le_pow_left₀ bot_le he _).trans_eq (nil_sum hi hh)
  exact fun f hf => Ideal.mem_bot.mp (hnil (Ideal.mem_map_of_mem φ hf))

end Singmaster.Decoder
