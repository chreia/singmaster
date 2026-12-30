module

public import Pascal.MixedPair.API

/-!
# A triangular expansion in two products

Expand the power of Y first. Extending the running product through the
second interval introduces X to the power p, using exactly the degree
released in Y. Only after the Y exponent has been reduced do we expand X.
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Products

variable {R : Type*} [CommRing R] {p M A B c a b j : ℕ}

/-- The first j factors of the second product. -/
def segment (A c j : ℕ) (x y : R) :=
  P (min j A) (y - (c : R)) * P (j-A) (y-x)

def strip (p A B c i j r : ℕ) (x y : R) :=
  y^r * segment A c j (x^p) (y^p) * Collapse.second A B c (x^p) (y^p)^i

theorem extend (j : ℕ) (x : R) : P (j+1) x = P j x * (x - j) := by
  rw [P, P, Finset.prod_range_succ]

theorem strip_left (hj : j < A) (p B c i r : ℕ) (x y : R) :
    strip p A B c i j (r+p) x y =
      strip p A B c i (j+1) r x y + ((c+j : ℕ) : R) * strip p A B c i j r x y := by
  unfold strip segment
  rw [Nat.min_eq_left hj.le, Nat.min_eq_left hj, Nat.sub_eq_zero_of_le hj.le,
    Nat.sub_eq_zero_of_le hj, extend, pow_add, Nat.cast_add]
  ring

theorem strip_right (hj : A ≤ j) (p B c i r : ℕ) (x y : R) :
    strip p A B c i j (r+p) x y =
      strip p A B c i (j+1) r x y + ((j-A : ℕ) : R) * strip p A B c i j r x y +
        x^p * strip p A B c i j r x y := by
  unfold strip segment
  rw [Nat.min_eq_right hj, Nat.min_eq_right (show A ≤ j+1 by omega),
    show j+1-A = (j-A)+1 by omega, extend, pow_add]
  ring

theorem strip_full (hM : A+B = M) (p c i r : ℕ) (x y : R) :
    strip p A B c i M r x y = strip p A B c (i+1) 0 r x y := by
  unfold strip segment
  rw [Nat.min_eq_right (show A ≤ M by omega), show M-A = B by omega,
    Nat.zero_min, Nat.zero_sub, show P 0 (y^p-(c:R)) = 1 by simp [P],
    show P 0 (y^p-x^p) = 1 by simp [P], pow_succ]
  unfold Collapse.second
  ring

/-- Complete expansion with a joint degree bound. The predicate only needs
to be closed under finite sums, since all coefficients are natural numbers. -/
theorem expand_pair (hp : 0 < p) (hm : 0 < M) (hM : A+B = M)
    (x y t : R) (Good : R → Prop) (zero : Good 0)
    (add : ∀ u v, Good u → Good v → Good (u+v))
    (h : ∀ i j r l k s : ℕ, j < M → r < p → k < M → s < p →
      Pair.length p M i j r + Pair.length p M l k s ≤ a+b →
      Good (t * (Pair.piece p M i j r x * strip p A B c l k s x y))) :
    Good (t * (x^a * y^b)) := by
  have scalar (j : ℕ) (u : R) (hu : Good u) : Good ((j : R)*u) := by
    induction j with
    | zero => simpa using zero
    | succ j ih => rw [Nat.cast_succ, add_mul, one_mul]; exact add _ _ ih hu
  suffices all : ∀ s z l k : ℕ, k < M → z + Pair.length p M l k s ≤ a+b →
      Good (t * (x^z * strip p A B c l k s x y)) by
    simpa [strip, segment, P] using all b a 0 0 hm (by simp [Pair.length])
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro z l k hk hlen
    by_cases hs : s < p
    · refine Pair.expand_prefix hp hm x (fun u => Good (t * (u * strip p A B c l k s x y)))
        ?_ ?_ ?_
      · intro u v hu hv
        simpa only [add_mul, mul_add] using add _ _ hu hv
      · intro j u hu
        convert scalar j _ hu using 1
        ring
      · intro i j r hj hr hg
        exact h i j r l k s hj hr hk hs (by omega)
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hs)
    have hw : w < p+w := by omega
    have next : Good (t * (x^z * strip p A B c l (k+1) w x y)) := by
      have hl : Pair.length p M l (k+1) w = Pair.length p M l k (p+w) := by
        unfold Pair.length
        ring
      by_cases he : k+1 < M
      · exact ih w hw z l (k+1) he (by omega)
      rw [show k+1 = M by omega, strip_full hM]
      have hl' : Pair.length p M (l+1) 0 w = Pair.length p M l (k+1) w := by
        rw [show k+1 = M by omega]
        unfold Pair.length
        ring
      exact ih w hw z (l+1) 0 hm (by omega)
    have rest : Good (t * (x^z * strip p A B c l k w x y)) :=
      ih w hw z l k hk (by unfold Pair.length at *; omega)
    have scaled (j : ℕ) : Good (t * (x^z * ((j : R) * strip p A B c l k w x y))) := by
      convert scalar j _ rest using 1
      ring
    rw [Nat.add_comm p]
    rcases lt_or_ge k A with hl | hr
    · rw [strip_left hl, mul_add, mul_add]
      exact add _ _ next (scaled _)
    · rw [strip_right hr, mul_add, mul_add, mul_add, mul_add]
      refine add _ _ (add _ _ next (scaled _)) ?_
      rw [← mul_assoc (x^z), ← pow_add]
      exact ih w hw (z+p) l k hk (by unfold Pair.length at *; omega)

end Singmaster.MixedPair
