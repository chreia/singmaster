module

public import Wide.Polarization.Linear.API
public import Mathlib.Algebra.CharP.Frobenius

/-!
# Separating the exponents modulo the characteristic

A polynomial is a sum of products of a monomial with small exponents and
a p-th power. On such a product the two factors may be projected separately.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear.Residue

open MvPolynomial

variable {τ ι K : Type} [CommRing K] {p : ℕ}

def low (p : ℕ) (d : τ →₀ ℕ) := d.mapRange (· % p) (Nat.zero_mod p)

def high (p : ℕ) (d : τ →₀ ℕ) := d.mapRange (· / p) (Nat.zero_div p)

theorem decompose (p : ℕ) (d : τ →₀ ℕ) : low p d + p • high p d = d := by
  ext j
  simp only [low, high, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.smul_apply,
    smul_eq_mul, Nat.mod_add_div]

theorem degree_parts (p : ℕ) (d : τ →₀ ℕ) :
    (low p d).degree + (high p d).degree * p = d.degree := by
  have e := congrArg Finsupp.degree (decompose p d)
  rwa [map_add, map_nsmul, smul_eq_mul, mul_comm p] at e

theorem low_add {l : τ →₀ ℕ} (hl : ∀ j, l j < p) (d : τ →₀ ℕ) :
    low p (l + p • d) = l := by
  ext j
  simp only [low, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.smul_apply,
    smul_eq_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hl j)]

theorem high_add {l : τ →₀ ℕ} (hl : ∀ j, l j < p) (d : τ →₀ ℕ) :
    high p (l + p • d) = d := by
  ext j
  have hp : 0 < p := (Nat.zero_le _).trans_lt (hl j)
  simp only [high, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.smul_apply,
    smul_eq_mul, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hl j), zero_add]

theorem low_lt (hp : 0 < p) (d : τ →₀ ℕ) (j : τ) : low p d j < p := by
  simpa only [low, Finsupp.mapRange_apply] using Nat.mod_lt (d j) hp

theorem mono_split (p : ℕ) (d : τ →₀ ℕ) :
    (monomial d 1 : MvPolynomial τ K) =
      monomial (low p d) 1 * monomial (high p d) 1 ^ p := by
  rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one, decompose]

theorem mono_smul (d : τ →₀ ℕ) (c : K) :
    monomial d c = c • monomial d (1 : K) := by
  rw [smul_eq_C_mul, C_mul_monomial, mul_one]

variable (p) (r : τ → MvPolynomial ι K) (T : MvPolynomial τ K →ₗ[K] MvPolynomial ι K)

/-- Evaluate the remainders using r and apply T to the quotients. -/
def lift : MvPolynomial τ K →ₗ[K] MvPolynomial ι K :=
  (basisMonomials τ K).constr K fun d =>
    aeval r (monomial (low p d) (1 : K)) * T (monomial (high p d) 1) ^ p

theorem lift_mono (d : τ →₀ ℕ) (a : K) :
    lift p r T (monomial d a) =
      a • (aeval r (monomial (low p d) (1 : K)) * T (monomial (high p d) 1) ^ p) := by
  rw [mono_smul d a, map_smul]
  congr 1
  simpa only [lift, coe_basisMonomials] using
    (basisMonomials τ K).constr_basis K (fun e =>
      aeval r (monomial (low p e) (1 : K)) * T (monomial (high p e) 1) ^ p) d

theorem lift_homogeneous (hr : ∀ j, (r j).IsHomogeneous 1)
    (hT : ∀ {n : ℕ} {F : MvPolynomial τ K}, F.IsHomogeneous n → (T F).IsHomogeneous n)
    {n : ℕ} {F : MvPolynomial τ K} (hF : F.IsHomogeneous n) :
    (lift p r T F).IsHomogeneous n := by
  rw [← support_sum_monomial_coeff F, map_sum]
  apply IsHomogeneous.sum
  intro d hd
  have hdeg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.mp hd)
  rw [lift_mono, smul_eq_C_mul, ← hdeg, ← degree_parts p d]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.mul
  · simpa only [one_mul] using
      (isHomogeneous_monomial (1 : K) (d := low p d) rfl).aeval r hr
  · exact (hT (isHomogeneous_monomial _ rfl)).pow p

variable [Fact p.Prime] [CharP K p]

theorem lift_block {l : τ →₀ ℕ} (hl : ∀ j, l j < p) (F : MvPolynomial τ K) :
    lift p r T (monomial l 1 * F ^ p) = aeval r (monomial l (1 : K)) * T F ^ p := by
  induction F using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [monomial_pow, monomial_mul_monomial, one_mul, lift_mono, low_add hl, high_add hl,
      mono_smul d a, map_smul, smul_eq_C_mul, smul_eq_C_mul, mul_pow, map_pow C a p, mul_left_comm]
  | add F G hF hG =>
    rw [add_pow_char, mul_add, map_add, hF, hG, map_add, add_pow_char, mul_add]

theorem lift_one (h : T 1 = 1) : lift p r T 1 = 1 := by
  have h0 : ∀ j, (0 : τ →₀ ℕ) j < p := fun _ => (Fact.out : p.Prime).pos
  simpa [monomial_zero', h] using lift_block p r T h0 1

end Singmaster.Polarization.Linear.Residue
