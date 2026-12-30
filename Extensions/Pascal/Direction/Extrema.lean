module

public import Pascal.Examples.Lower
public import Pascal.Affine.Parity
public import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Factorial

/-!
# The lower and upper limits of the multiplicities

The first and penultimate columns give the lower bound at every entry
above two. Primes attain it. A central occurrence, the only cause of
odd multiplicity, forces at most five positions eventually.
-/

@[expose] public section

namespace Singmaster

open Filter

theorem at_least_two {t : ℕ} (ht : 3 ≤ t) : 2 ≤ (countedPairs t).ncard := by
  have hs : ({(t,1), (t,t-1)} : Set (ℕ × ℕ)) ⊆ countedPairs t := by
    rintro p (rfl | hp)
    · exact ⟨by decide,by omega,Nat.choose_one_right _⟩
    rw [Set.mem_singleton_iff] at hp
    subst p
    exact ⟨by omega,by omega,(Nat.choose_symm (by omega)).trans (Nat.choose_one_right _)⟩
  rw [← Set.ncard_pair (show (t,1) ≠ (t,t-1) by simp; omega)]
  exact Set.ncard_le_ncard hs (solutions_finite _)

private theorem row_strict {n k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n) : n < n.choose k := by
  induction hk with
  | refl =>
    have := Nat.mul_le_mul_left n (show 3 ≤ n-1 by omega)
    rw [Nat.choose_two_right]
    omega
  | step hk ih => exact (ih (by omega)).trans_le (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem prime_two {p : ℕ} (hp : p.Prime) (hp' : 3 ≤ p) : (countedPairs p).ncard = 2 := by
  refine le_antisymm ?_ (at_least_two hp')
  have h := Positions.of_columns (t := p) {1} (by
    intro n k h
    have hk := h.1.1
    apply Finset.mem_singleton.mpr
    by_contra hne
    have he := Nat.choose_mul_factorial_mul_factorial h.1.2.1.le
    rw [h.1.2.2, Nat.mul_assoc] at he
    have hn := hp.dvd_factorial.mp ⟨_, he.symm⟩
    exact (row_strict (show 2 ≤ k by omega) h.2).not_ge (h.1.2.2.le.trans hn))
  simpa using h

namespace Affine

variable (hs : FullSparse)
include hs

theorem extrema :
    liminf (fun t => (countedPairs t).ncard) atTop = 2 ∧
    (limsup (fun t => (countedPairs t).ncard) atTop = 6 ∨
      limsup (fun t => (countedPairs t).ncard) atTop = 8) := by
  let f := fun t => (countedPairs t).ncard
  have hl : ∀ᶠ t in atTop, 2 ≤ f t := (eventually_ge_atTop 3).mono fun _ => at_least_two
  obtain ⟨T,hT⟩ := eventual_six_or_eight hs
  have h : ∀ᶠ t in atTop, f t ≤ 6 ∨ f t = 8 := (eventually_ge_atTop T).mono hT
  have hu : ∀ᶠ t in atTop, f t ≤ 8 := h.mono fun _ h' => by omega
  have bdd := isBoundedUnder_of_eventually_le hu
  have cobdd := isCoboundedUnder_le_of_le atTop (f := f) (fun _ => Nat.zero_le _)
  constructor
  · refine le_antisymm (liminf_le_of_frequently_le ?_) (le_liminf_of_le bdd.isCoboundedUnder_ge hl)
    apply frequently_atTop.mpr
    intro B
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (max B 3)
    exact ⟨p,(le_max_left _ _).trans hp,(prime_two hpr ((le_max_right _ _).trans hp)).le⟩
  · by_cases h₈ : ∃ᶠ t in atTop, f t = 8
    · exact Or.inr (le_antisymm (limsup_le_of_le cobdd hu)
        (le_limsup_of_frequently_le (h₈.mono fun _ ht => ht.ge) bdd))
    have h₆ := h.and (not_frequently.mp h₈)
    exact Or.inl (le_antisymm (limsup_le_of_le cobdd (h₆.mono fun _ ht => ht.1.resolve_right ht.2))
      (le_limsup_of_frequently_le (frequently_atTop.mpr frequently_six) bdd))

end Affine
end Singmaster
