module

public import Pascal.Products.Transport

/-!
# Positive Taylor coefficients at the arithmetic centers

Since every first coordinate is at least the corresponding length, all
factors X + x - j have nonnegative coefficients. The exact sum of the
absolute Taylor coefficients follows by evaluation at the all-ones vector.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial

variable {σ : Type*} {M : ℕ} {F G : MvPolynomial σ ℤ}

noncomputable def totalMass (F : MvPolynomial σ ℤ) : ℕ :=
  ∑ i ∈ F.support, (F.coeff i).natAbs

theorem coeff_le_totalMass (F : MvPolynomial σ ℤ) (i : σ →₀ ℕ) :
    (F.coeff i).natAbs ≤ totalMass F := by
  by_cases hi : i ∈ F.support
  · exact Finset.single_le_sum (fun j _ => Nat.zero_le (F.coeff j).natAbs) hi
  · rw [notMem_support_iff.mp hi, Int.natAbs_zero]
    exact Nat.zero_le _

/-- A witness that all coefficients are nonnegative. -/
def NatLift (F : MvPolynomial σ ℤ) : Prop :=
  ∃ U : MvPolynomial σ ℕ, MvPolynomial.map (Nat.castRingHom ℤ) U = F

namespace NatLift

theorem mul (hf : NatLift F) (hg : NatLift G) : NatLift (F*G) := by
  obtain ⟨U, rfl⟩ := hf
  obtain ⟨V, rfl⟩ := hg
  exact ⟨U * V, map_mul _ _ _⟩

theorem power (hf : NatLift F) (k : ℕ) : NatLift (F^k) := by
  obtain ⟨U, rfl⟩ := hf
  exact ⟨U^k, map_pow _ _ _⟩

theorem nonneg (hf : NatLift F) (i : σ →₀ ℕ) : 0 ≤ F.coeff i := by
  obtain ⟨U, rfl⟩ := hf
  rw [coeff_map]
  exact Int.natCast_nonneg _

theorem mass (hf : NatLift F) : (totalMass F : ℤ) = eval 1 F := by
  rw [totalMass, Nat.cast_sum, eval_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [abs_of_nonneg (hf.nonneg i)]

theorem shift_monomial (z : σ → ℕ) (s : σ →₀ ℕ) :
    NatLift (shift (fun j => (z j : ℤ)) (monomial s 1)) := by
  refine ⟨shift z (monomial s 1), ?_⟩
  rw [map_shift (Nat.castRingHom ℤ) (z := z) (w := fun j => (z j : ℤ)) (fun _ => rfl), map_monomial, map_one]

theorem shift_P (z : σ → ℕ) (j : σ) (hz : M ≤ z j) :
    NatLift (shift (fun i => (z i : ℤ)) (P M (X j))) := by
  refine ⟨∏ k ∈ Finset.range M, (X j + C (z j - k)), ?_⟩
  rw [P, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro k hk
  have hkj := (Finset.mem_range.mp hk).le.trans hz
  rw [map_add, map_X, map_C, map_sub, shift_X, map_natCast (shift _) k]
  change X j + C ((↑(z j - k) : ℤ)) = X j + C (z j : ℤ) - (k : MvPolynomial σ ℤ)
  rw [Nat.cast_sub hkj, map_sub, map_natCast C k, add_sub_assoc]

end NatLift

theorem eval_one_shift {R : Type*} [CommSemiring R] (z : σ → R) (F : MvPolynomial σ R) :
    eval 1 (shift z F) = eval (fun j => 1 + z j) F := by
  have he : (eval 1).comp (shift z) = eval (fun j => 1 + z j) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro j
      simp
  exact DFunLike.congr_fun he F

theorem totalMass_shift_monomial [Fintype σ] (z : σ → ℕ) (s : σ →₀ ℕ) :
    totalMass (shift (fun j => (z j : ℤ)) (monomial s 1)) = ∏ j, (z j + 1)^(s j) := by
  apply Nat.cast_injective (R := ℤ)
  rw [(NatLift.shift_monomial z s).mass, eval_one_shift, eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, add_comm]

theorem totalMass_shift_P (z : σ → ℕ) (j : σ) (hz : M ≤ z j) :
    totalMass (shift (fun i => (z i : ℤ)) (P M (X j))) = (z j + 1).descFactorial M := by
  apply Nat.cast_injective (R := ℤ)
  rw [(NatLift.shift_P z j hz).mass, eval_one_shift, map_P, eval_X, ← P_natCast,
    Nat.cast_add, Nat.cast_one, add_comm]

theorem totalMass_mul (hf : NatLift F) (hg : NatLift G) :
    totalMass (F*G) = totalMass F * totalMass G := by
  apply Nat.cast_injective (R := ℤ)
  rw [(hf.mul hg).mass, Nat.cast_mul, hf.mass, hg.mass, map_mul]

theorem totalMass_pow (hf : NatLift F) (k : ℕ) :
    totalMass (F^k) = totalMass F ^ k := by
  apply Nat.cast_injective (R := ℤ)
  rw [(hf.power k).mass, Nat.cast_pow, hf.mass, map_pow]

theorem totalMass_shift_block [Fintype σ] (z : σ → ℕ) (j : σ) (hz : M ≤ z j)
    (k : ℕ) (s : σ →₀ ℕ) :
    totalMass (shift (fun i => (z i : ℤ)) (P M (X j)^k * monomial s 1)) =
      (z j + 1).descFactorial M ^ k * ∏ i, (z i + 1)^(s i) := by
  rw [map_mul, map_pow, totalMass_mul ((NatLift.shift_P z j hz).power k)
    (NatLift.shift_monomial z s), totalMass_pow (NatLift.shift_P z j hz),
    totalMass_shift_P z j hz, totalMass_shift_monomial]

theorem coeff_shift_block_le [Fintype σ] (z : σ → ℕ) (j : σ) (hz : M ≤ z j)
    (k : ℕ) (s i : σ →₀ ℕ) :
    ((shift (fun l => (z l : ℤ)) (P M (X j)^k * monomial s 1)).coeff i).natAbs ≤
      (z j + 1)^(M*k) * ∏ l, (z l + 1)^(s l) := by
  apply (coeff_le_totalMass _ _).trans
  rw [totalMass_shift_block z j hz, pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.descFactorial_le_pow _ _) _)

end Singmaster.Products
