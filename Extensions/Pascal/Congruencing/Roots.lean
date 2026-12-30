module

public import Pascal.Congruencing.Newton
public import Mathlib.Algebra.Field.ZMod

/-!
# Matching roots over prime power rings

Reduce the product modulo the prime to pair its roots. All factors except
the matched one are units in the original ring, so that factor must be
zero already at the full precision.
-/

@[expose] public section

namespace Singmaster.Vinogradov

open Finset
variable {k p d : ℕ}

theorem perm_of_prod_sub {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (hu : ∀ a, f a ≠ 0 → IsUnit a)
    {x y : Fin k → R} (hx : Function.Injective fun i => f (x i))
    (h : ∀ z : R, ∏ i, (x i - z) = ∏ i, (y i - z)) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, x i = y (σ i) := by
  have hzero (i : Fin k) : ∏ j, (y j - x i) = 0 := by
    rw [← h]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have hmatch (i : Fin k) : ∃ j, f (x i) = f (y j) := by
    have ht := congrArg f (hzero i)
    rw [map_prod, map_zero] at ht
    obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp ht
    rw [map_sub, sub_eq_zero] at hj
    exact ⟨j,hj.symm⟩
  choose g hg using hmatch
  have hi : Function.Injective g := by
    intro i j he
    exact hx ((hg i).trans (by rw [he, ← hg]))
  let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)
  have hs (i : Fin k) : f (x i) = f (y (σ i)) := hg i
  refine ⟨σ, fun i => ?_⟩
  have ht : IsUnit (∏ j ∈ univ.erase (σ i), (y j - x i)) := by
    apply hu
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨l,rfl⟩ := σ.surjective j
    rw [map_sub, sub_ne_zero, ← hs]
    intro he
    exact (mem_erase.mp hj).1 (congrArg σ (hx he))
  apply Eq.symm
  apply sub_eq_zero.mp
  apply ht.mul_left_inj.mp
  rw [zero_mul, mul_prod_erase _ (fun j => y j - x i) (mem_univ _), hzero]

variable [Fact p.Prime]

theorem perm_of_sums_mod (hp : k < p) (hd : 0 < d)
    (f : ZMod (p^d) →+* ZMod p) {x y : Fin k → ZMod (p^d)}
    (hx : Function.Injective fun i => f (x i))
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, x i = y (σ i) := by
  have hp' : p.Prime := Fact.out
  have hu (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : IsUnit (j : ZMod (p^d)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp' hd).mpr
      (Nat.not_dvd_of_pos_of_lt hj (hjk.trans_lt hp))
  refine perm_of_prod_sub f ?_ hx (prod_sub_of_sums hu hs)
  intro a ha
  rw [← ZMod.natCast_zmod_val a] at ha ⊢
  rw [map_natCast, Ne, CharP.cast_eq_zero_iff (ZMod p) p] at ha
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp' hd).mpr ha

/-- Integer power sums determine the tuple up to permutation modulo the full prime power. -/
theorem perm_of_sums (hp : k < p) (x y : Fin k → ℤ)
    (hx : Function.Injective fun i => (x i : ZMod p))
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (∑ i, x i ^ j) ≡ (∑ i, y i ^ j) [ZMOD (p:ℤ)^k]) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, x i ≡ y (σ i) [ZMOD (p:ℤ)^k] := by
  by_cases hk : k = 0
  · subst k
    exact ⟨Equiv.refl _, fun i => i.elim0⟩
  let f := ZMod.castHom (dvd_pow_self p hk) (ZMod p)
  have ht : Function.Injective fun i => f (x i : ZMod (p^k)) := by
    simpa only [map_intCast] using hx
  have hs' (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      ∑ i, (x i : ZMod (p^k)) ^ j = ∑ i, (y i : ZMod (p^k)) ^ j := by
    have hr := hs j hj hjk
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff] at hr
    simpa only [Int.cast_sum, Int.cast_pow] using hr
  obtain ⟨σ,hσ⟩ := perm_of_sums_mod hp (Nat.pos_of_ne_zero hk) f ht hs'
  exact ⟨σ, fun i => by rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]; exact hσ i⟩

theorem perm_of_sums_nat (hp : k < p) (x y : Fin k → ℕ)
    (hx : Function.Injective fun i => x i % p)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (∑ i, x i ^ j) ≡ (∑ i, y i ^ j) [MOD p^k]) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, x i ≡ y (σ i) [MOD p^k] := by
  by_cases hk : k = 0
  · subst k
    exact ⟨Equiv.refl _, fun i => i.elim0⟩
  let f := ZMod.castHom (dvd_pow_self p hk) (ZMod p)
  have ht : Function.Injective fun i => f (x i : ZMod (p^k)) := by
    simp only [map_natCast]
    intro i j hij
    exact hx ((ZMod.natCast_eq_natCast_iff _ _ _).mp hij)
  have hs' (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      ∑ i, (x i : ZMod (p^k)) ^ j = ∑ i, (y i : ZMod (p^k)) ^ j := by
    have hr := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hs j hj hjk)
    simpa only [Nat.cast_sum, Nat.cast_pow] using hr
  obtain ⟨σ,hσ⟩ := perm_of_sums_mod hp (Nat.pos_of_ne_zero hk) f ht hs'
  exact ⟨σ, fun i => (ZMod.natCast_eq_natCast_iff _ _ _).mp (hσ i)⟩

end Singmaster.Vinogradov
