module

public import Wide.Polarization.Linear.Positive
public import Wide.Polarization.Nested

/-!
# Transfer to large prime fields

The stabilized Laplacian has integral entries at every fixed degree.
Real injectivity gives simultaneous injectivity in the required degrees
for all sufficiently large primes.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open Finset MvPolynomial
open scoped Classical

variable {ι σ : Type} {q : ℕ}
  (K : Type) [CommRing K] (A : σ → ι → ℤ)

private def castVec (u : Vec σ q ℤ) : Vec σ q K := fun d => (u d : K)

private theorem cast_sum {J : Type} [Fintype J] (u : J → Vec σ q ℤ) :
    castVec K (∑ j, u j) = ∑ j, castVec K (u j) := by
  funext d
  simp [castVec, Finset.sum_apply]

private theorem cast_sub (u v : Vec σ q ℤ) :
    castVec K (u-v) = castVec K u - castVec K v := by
  funext d
  simp [castVec]

private theorem cast_add (u v : Vec σ q ℤ) :
    castVec K (u+v) = castVec K u + castVec K v := by
  funext d
  simp [castVec]

private theorem cast_cut (n : ℕ) (u : Vec σ q ℤ) :
    castVec K (cut q ℤ n u) = cut q K n (castVec K u) := by
  funext d
  simp [castVec]

variable [Fintype σ]

private theorem cast_inc (i : ι) (u : Vec σ q ℤ) :
    castVec K (inc q ℤ A i u) = inc q K A i (castVec K u) := by
  funext d
  simp [castVec, inc_apply, raise, extend, Finset.sum_apply]

private theorem cast_dec (i : ι) (u : Vec σ q ℤ) :
    castVec K (dec q ℤ A i u) = dec q K A i (castVec K u) := by
  funext d
  simp [castVec, dec_apply, lower, extend, Finset.sum_apply]

variable [Fintype ι]

theorem stable_cast (n : ℕ) (u : System ι σ q ℤ) (i : ι) (d : Box σ q) :
    stable q K A n (fun j c => (u j c:K)) i d = (stable q ℤ A n u i d:K) := by
  change stable q K A n (fun j => castVec K (u j)) i d =
    castVec K (stable q ℤ A n u i) d
  simp only [stable_apply, lap_apply, Pi.add_apply, Pi.sub_apply,
    adj_apply, combine_apply, skew_apply, piece_apply, cast_sum, cast_add, cast_sub,
    cast_inc, cast_dec, cast_cut]

variable {A} [Nonempty σ]

theorem Moments.injective_large_primes (h : Moments A) (hq : 2 ≤ q)
    {n : ℕ} (hn : 100*n ≤ Fintype.card σ * q) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p → Function.Injective (stable q (ZMod p) A n) :=
  nested_injective_large_primes (fun K _ => stable q K A n)
    (fun K _ => stable_cast K A n) (h.real_injective hq hn)

theorem Moments.injective_through (h : Moments A) (hq : 2 ≤ q)
    {D : ℕ} (hd : 100*D ≤ Fintype.card σ * q) :
    ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
      ∀ n < D, Function.Injective (stable q (ZMod p) A n) := by
  induction D with
  | zero => exact ⟨0,fun _ _ _ _ hn => False.elim (Nat.not_lt_zero _ hn)⟩
  | succ D ih =>
    have hD : 100*D ≤ Fintype.card σ * q := by omega
    obtain ⟨P,hP⟩ := ih hD
    obtain ⟨Q,hQ⟩ := h.injective_large_primes hq hD
    refine ⟨max P Q,fun p _ hp n hn => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
    · exact hP p ((le_max_left _ _).trans hp) n hlt
    · exact hQ p ((le_max_right _ _).trans hp)

end Singmaster.Polarization.Linear
