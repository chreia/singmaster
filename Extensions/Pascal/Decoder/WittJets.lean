module

public import Pascal.Decoder.Mixed

/-!
# Products of separate Witt jets

In each good block keep all monomials through weight Jp. The bad blocks
are unrestricted variables throughout. Translation acts only on good
blocks, so no choice of center is needed in a bad block.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Graph MvPolynomial

variable {K ι : Type*} [CommRing K] [DecidableEq ι]
variable {p J : ℕ} {j : ι} {bad : Finset ι}

/-- Terms outside any one of the good-block cutoffs are discarded. -/
def badTerms (K : Type*) [CommRing K] (p J : ℕ) (bad : Finset ι) : Ideal (Pool ι K) :=
  discard K (fun e => ∃ j ∉ bad, J * p < indexWeight (localWeight p j) e)
    (by
      rintro i e ⟨j, hj, h⟩
      exact ⟨j, hj, by rw [index_add]; exact h.trans_le (Nat.le_add_left _ _)⟩)

theorem badTerms_mem {f : Pool ι K} :
    f ∈ badTerms K p J bad ↔
      ∀ e ∈ f.support, ∃ j ∉ bad, J * p < indexWeight (localWeight p j) e := Iff.rfl

theorem in_good (K : Type*) [CommRing K] (p J : ℕ) (hj : j ∉ bad) :
    orderIdeal K (localWeight p j) (J * p + 1) ≤ badTerms K p J bad :=
  fun _ hf e he => ⟨j, hj, hf e he⟩

theorem place_weight (p : ℕ) (j : ι) (e : Increment →₀ ℕ) :
    indexWeight (localWeight p j) (Finsupp.mapDomain (Prod.mk j) e) = jetWeight p e := by
  rw [indexWeight, Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => Nat.mul_add _ _ _)]
  simp [localWeight, jetWeight, indexWeight]

theorem place_order {f : Jet K} {d : ℕ} (j : ι)
    (h : f ∈ orderIdeal K (incrementWeight p) d) :
    place j f ∈ orderIdeal K (localWeight p j) d := by
  classical
  rw [← support_sum_monomial_coeff f, map_sum]
  refine Ideal.sum_mem _ fun i hi => ?_
  change rename (Prod.mk j) (monomial i (f.coeff i)) ∈ _
  rw [rename_monomial]
  intro e he
  rw [Finset.mem_singleton.mp (support_monomial_subset he), place_weight]
  exact h i hi

/-- The value ring after the independent good-block cutoffs. -/
abbrev WittJets (K : Type*) [CommRing K] (p J : ℕ) (bad : Finset ι) :=
  Pool ι K ⧸ badTerms K p J bad

noncomputable def cut (K : Type*) [CommRing K] (p J : ℕ) (bad : Finset ι) :
    Pool ι K →+* WittJets K p J bad :=
  Ideal.Quotient.mk _

theorem cut_eq_zero {f : Pool ι K} :
    cut K p J bad f = 0 ↔ f ∈ badTerms K p J bad := Ideal.Quotient.eq_zero_iff_mem

theorem cut_place (hj : j ∉ bad) {f : Jet K}
    (h : f ∈ orderIdeal K (incrementWeight p) (J * p + 1)) :
    cut K p J bad (place j f) = 0 :=
  cut_eq_zero.mpr (in_good K p J hj (place_order j h))

variable [Fact p.Prime] [CharP K p]

noncomputable def poolShift (a : Fin 4 → W p K) (bad : Finset ι) :
    Pool ι K →+* Pool ι K :=
  eval₂Hom C fun v =>
    if v.1 ∈ bad then X v else place v.1 (wShift a (X v.2))

@[simp] theorem poolShift_C (a : Fin 4 → W p K) (bad : Finset ι) (u : K) :
    poolShift a bad (C u) = C u := by rw [poolShift, eval₂Hom_C]

theorem poolShift_place (a : Fin 4 → W p K) (hj : j ∉ bad) (f : Jet K) :
    poolShift a bad (place j f) = place j (wShift a f) := by
  have he : (poolShift a bad).comp (place j) = (place j).comp (wShift a) := by
    apply MvPolynomial.ringHom_ext
    · intro u
      simp
    · intro s
      rw [RingHom.comp_apply, place_X, poolShift, eval₂Hom_X']
      exact ite_eq_right hj
  exact DFunLike.congr_fun he f

/-- The Witt part of the product jet map. -/
noncomputable def wProbe (a : Fin 4 → W p K) (J : ℕ) (bad : Finset ι) :
    Pool ι K →+* WittJets K p J bad :=
  (cut K p J bad).comp (poolShift a bad)

theorem wProbe_place (a : Fin 4 → W p K) (hj : j ∉ bad) (J : ℕ) (f : Jet K) :
    wProbe a J bad (place j f) = cut K p J bad (place j (wShift a f)) := by
  rw [wProbe, RingHom.comp_apply, poolShift_place a hj]

theorem wProbe_zero {a : Fin 4 → W p K} (hj : j ∉ bad) {f : Jet K}
    (h : wShift a f ∈ orderIdeal K (incrementWeight p) (J * p + 1)) :
    wProbe a J bad (place j f) = 0 := by
  rw [wProbe_place a hj]
  exact cut_place hj h

omit [Fact p.Prime] [CharP K p] in
/-- Read any permitted coefficient, with an unrestricted multiplicative
test polynomial in all the increment variables. -/
theorem cut_coeff {f g : Pool ι K} (h : cut K p J bad f = cut K p J bad g)
    (v : Pool ι K) {e : (ι × Increment) →₀ ℕ}
    (he : ∀ j ∉ bad, indexWeight (localWeight p j) e ≤ J * p) :
    (v * f).coeff e = (v * g).coeff e := by
  have hs : v * f - v * g ∈ badTerms K p J bad :=
    cut_eq_zero.mp (by rw [map_sub, map_mul, map_mul, h, sub_self])
  apply sub_eq_zero.mp
  rw [← coeff_sub]
  by_contra hne
  obtain ⟨i, hi, hgt⟩ := hs e (mem_support_iff.mpr hne)
  exact (he i hi).not_gt hgt

end Singmaster.Decoder
