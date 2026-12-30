module

public import Wide.FixedWide.Support
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Multiplying the second positive variable by the first mark polynomial
-/

@[expose] public section

namespace Singmaster.FixedWide

open Singmaster.Contact Singmaster.Contact.Slot MvPolynomial

variable {p m h k : ℕ} {K : Type*} [CommRing K]

noncomputable def roots (a : Fin h → K) : Poly K :=
  ∏ i, (X x - C (a i))

theorem roots_ne [IsDomain K] (a : Fin h → K) : roots a ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ hi
  have he := congrArg (eval (fun _ => a i+1)) hi
  simp at he

theorem cap_linear_prod (a : Fin h → K) (s : Finset (Fin h)) (θ : Point ℕ)
    (b : K) : Cap θ (θ x*s.card) (∏ i ∈ s, (C b + X x - C (a i))) := by
  induction s using Finset.induction_on with
  | empty => simpa using Cap.const θ (1 : K)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm]
    apply Cap.times _ ih
    exact (((Cap.const θ b).mono (Nat.zero_le _)).plus (Cap.var_bound θ x)).minus
      ((Cap.const θ _).mono (Nat.zero_le _))

theorem roots_cap (a : Fin h → K) (θ : Point ℕ) : Cap θ (θ x*h) (roots a) := by
  simpa [roots] using cap_linear_prod a Finset.univ θ 0

noncomputable def twist (p : ℕ) (a : Fin h → K) : Poly K →+* Poly K :=
  eval₂Hom C (point (X x) (X y) (X z) (roots a ^ p * X w))

theorem twist_inj [IsDomain K] (p : ℕ) (a : Fin h → K) :
    Function.Injective (twist p a) := by
  let φ := algebraMap (Poly K) (FractionRing (Poly K))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  let ψ : Poly K →+* FractionRing (Poly K) := eval₂Hom (φ.comp C)
    (point (φ (X x)) (φ (X y)) (φ (X z)) (φ (X w)/(φ (roots a))^p))
  have he : ψ (roots a) = φ (roots a) := by
    simp [ψ, roots, map_prod, point]
  have hn : φ (roots a) ^ p ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff φ hinj).mpr (roots_ne a))
  have hl : ψ.comp (twist p a) = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ, twist]
    · intro i
      cases i <;> simp only [RingHom.comp_apply, twist, eval₂Hom_X', point, map_mul, map_pow, he]
      · simp [ψ, point]
      · simp [ψ, point]
      · simp [ψ, point]
      simp only [ψ, eval₂Hom_X', point]
      rw [mul_comm, div_mul_cancel₀ _ hn]
  intro f g hfg
  apply hinj
  rw [← hl]
  exact congrArg ψ hfg

theorem twist_cap {θ : Point ℕ} {b : ℕ} {f : Poly K} (a : Fin h → K)
    (hf : Cap (point (θ x) (θ y) (θ z) (θ x*h*p+θ w)) b f) :
    Cap θ b (twist p a f) := by
  apply cap_subst hf
  intro i
  cases i with
  | x => exact Cap.var_bound θ x
  | y => exact Cap.var_bound θ y
  | z => exact Cap.var_bound θ z
  | w => exact ((roots_cap a θ).power p).times (Cap.var_bound θ w)

set_option maxRecDepth 4096 in
theorem twist_bounds (hk : 2 ≤ k) (hm : m ≤ h) (hh : 375*h+3200 ≤ 376*m)
    (a : Fin h → K) (c : Input p h k → K) :
    Bounds p m k (twist p a (encode inputExp c)) := by
  apply bounds_caps.mpr
  refine ⟨twist_cap a ?_, twist_cap a ?_, twist_cap a (input_cap hk hm hh c)⟩
  · intro e he
    simpa [cost, point] using Nat.le_of_lt_succ (short_exp c e he).1
  · intro e he
    simp only [cost, point, zero_mul, one_mul, zero_add]
    have hw := (short_exp c e he).2
    omega

end Singmaster.FixedWide
