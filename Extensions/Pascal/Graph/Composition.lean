module

public import Pascal.Contact.Main

/-!
# Composition of invariant coefficients

Witt addition is associative and homogeneous for the slot weights. Thus an
iterated coefficient of weights i and j is a linear combination of ordinary
invariant coefficients of weight i+j.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {p : ℕ} {K : Type*} [CommRing K]

section Pure

variable {I : Type*}

def Pure (θ : I → ℕ) (d : ℕ) (F : MvPolynomial I K) : Prop :=
  ∀ i ∈ F.support, indexWeight θ i = d

namespace Pure

variable {θ : I → ℕ} {a b : ℕ} {F G : MvPolynomial I K}

theorem const (θ : I → ℕ) (r : K) : Pure θ 0 (C r) := by
  intro i hi
  have he : i = 0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := r) hi)
  simp [he, indexWeight]

theorem var_bound (θ : I → ℕ) (s : I) : Pure θ (θ s) (X s : MvPolynomial I K) := by
  intro i hi
  have he : i = Finsupp.single s 1 :=
    Finset.mem_singleton.mp (support_monomial_subset (s := Finsupp.single s 1) (a := (1 : K)) hi)
  rw [he, indexWeight, Finsupp.sum_single_index (by simp)]
  simp

theorem plus (hF : Pure θ a F) (hG : Pure θ a G) : Pure θ a (F+G) := by
  classical
  intro i hi
  exact (Finset.mem_union.mp (support_add hi)).elim (hF i) (hG i)

theorem neg (hF : Pure θ a F) : Pure θ a (-F) := by
  intro i hi
  exact hF i (by rwa [support_neg] at hi)

theorem sum {J : Type*} {s : Finset J} {H : J → MvPolynomial I K}
    (h : ∀ i ∈ s, Pure θ a (H i)) : Pure θ a (∑ i ∈ s, H i) := by
  classical
  intro j hj
  obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp (support_sum hj)
  exact h i hi j hij

theorem times (hF : Pure θ a F) (hG : Pure θ b G) : Pure θ (a+b) (F*G) := by
  classical
  intro i hi
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (support_mul F G hi)
  rw [← hF j hj, ← hG k hk]
  exact Finsupp.sum_add_index' (h := fun s e => θ s * e)
    (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)

theorem power (hF : Pure θ a F) (r : ℕ) : Pure θ (a*r) (F^r) := by
  induction r with
  | zero => simpa using const θ (1 : K)
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.times hF

theorem carry_bound {F G : MvPolynomial I K} (hF : Pure θ 1 F) (hG : Pure θ 1 G)
    (p : ℕ) : Pure θ p (carry p F G) := by
  unfold carry
  apply Pure.neg
  apply Pure.sum
  intro i hi
  have hip : i ≤ p := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  have h := ((hF.power i).times (hG.power (p-i))).times
    (const θ ((p.choose i / p : ℕ) : K))
  simpa only [Nat.one_mul, Nat.add_sub_of_le hip, Nat.add_zero, map_natCast] using h

end Pure
end Pure

theorem increments_pure (p : ℕ) (s : Slot) :
    Pure (incrementWeight p) (slotWeight p s) (add p delta xi s : Jet K) := by
  have h (i : Slot) : Pure (incrementWeight p) (slotWeight p i) (delta i : Jet K) :=
    Pure.var_bound _ (Sum.inl i)
  have h' (i : Slot) : Pure (incrementWeight p) (slotWeight p i) (xi i : Jet K) :=
    Pure.var_bound _ (Sum.inr i)
  cases s with
  | x => exact (h x).plus (h' x)
  | y => exact (h y).plus (h' y)
  | z => exact ((h z).plus (h' z)).plus (Pure.carry_bound (h x) (h' x) p)
  | w => exact ((h w).plus (h' w)).plus (Pure.carry_bound (h y) (h' y) p)

noncomputable def convolution (p : ℕ) (k : Exponent) : Jet K :=
  eval₂Hom (C : K →+* Jet K) (add p delta xi) (monomial k 1)

theorem convolution_pure (p : ℕ) (k : Exponent) :
    Pure (incrementWeight p) (cost (slotWeight p) k) (convolution p k : Jet K) := by
  rw [convolution, monomial_eval]
  have h := (Pure.const (incrementWeight p) (1 : K)).times
    (((increments_pure p x).power (k x)).times (((increments_pure p y).power (k y)).times
      (((increments_pure p z).power (k z)).times ((increments_pure p w).power (k w)))))
  rw [Nat.zero_add] at h
  simpa only [cost, map_one] using h


theorem jet_compose [Fact p.Prime] (f : Poly K) :
    jet p C X f = eval₂Hom C (add p delta xi) (expandAt p C X f) := by
  let σ : Poly (Poly K) →+* Jet (Poly K) := eval₂Hom C (add p delta xi)
  have he : (jet p C X : Poly K →+* Jet (Poly K)) = σ.comp (expandAt p C X) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, σ, jet, expandAt, eval₂Hom_C]
    · intro i
      rw [jet, eval₂Hom_X', RingHom.comp_apply, expandAt, eval₂Hom_X']
      change _ = (σ ∘ add p (C ∘ X) X) i
      have hs : σ ∘ (C ∘ X) = C ∘ X := by
        funext s
        simp only [σ, Function.comp_apply, eval₂Hom_C]
      have ht : σ ∘ X = add p delta xi := by
        funext s
        simp only [σ, Function.comp_apply, eval₂Hom_X']
      rw [map_add_witt, hs, ht, add_associative (Fact.out : p.Prime)]
  exact DFunLike.congr_fun he f

theorem convolution_map (p : ℕ) (k : Exponent) :
    MvPolynomial.map (C : K →+* Poly K) (convolution p k) = convolution p k := by
  rw [convolution, convolution, monomial_eval, monomial_eval]
  simp only [map_one, map_mul, map_pow, add, point, map_add, map_carry, delta, xi, map_X]

theorem convolution_coeff (p : ℕ) (k : Exponent) (a : Poly K) (i : Increment →₀ ℕ) :
    (eval₂Hom C (add p delta xi) (monomial k a) : Jet (Poly K)).coeff i =
    C ((convolution p k : Jet K).coeff i)*a := by
  have he : eval₂Hom C (add p delta xi) (monomial k a) =
      (C a : Jet (Poly K)) * convolution p k := by
    rw [convolution, monomial_eval, monomial_eval, map_one, one_mul]
  rw [he, coeff_C_mul, ← convolution_map, coeff_map, mul_comm]

/-- Iterating coefficient extraction preserves the sum of the two weights. -/
theorem invariant_comp [Fact p.Prime] (i j : Exponent) (f : Poly K) :
    ∃ (s : Finset Exponent) (c : Exponent → K),
      (∀ k ∈ s, cost (slotWeight p) k ≤ cost (slotWeight p) i + cost (slotWeight p) j) ∧
      invariantCoeff p i (invariantCoeff p j f) =
        ∑ k ∈ s, C (c k) * invariantCoeff p k f := by
  let s := (expandAt p C X f).support
  let c := fun k => (convolution p k : Jet K).coeff (joinIndex i j)
  let d := cost (slotWeight p) i + cost (slotWeight p) j
  refine ⟨s.filter (fun k => cost (slotWeight p) k ≤ d), c,
    fun k hk => (Finset.mem_filter.mp hk).2, ?_⟩
  change (expandAt p C X (invariantCoeff p j f)).coeff i = _
  rw [jet_coeff, jet_compose]
  conv_lhs => rw [← support_sum_monomial_coeff (expandAt p C X f), map_sum, coeff_sum]
  simp only [convolution_coeff]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hk'
  have hc : c k = 0 := by
    by_contra hne
    have hpure := convolution_pure p k (joinIndex i j) (mem_support_iff.mpr hne)
    change jetWeight p (joinIndex i j) = _ at hpure
    rw [join_weight] at hpure
    exact hk' (Finset.mem_filter.mpr ⟨hk, hpure.ge⟩)
  rw [hc, map_zero, zero_mul]

end Singmaster.Contact

