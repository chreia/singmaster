module

public import Pascal.MixedPair.Rows

/-!
# A square of the second axis belongs to the mixed product ideal

Expand one copy of the falling factorial by writing Y as X plus (Y-X).
The second copy supplies the entire shifted interval in Y, including any
marks that coincide after specialization. Both cofactors have row degree
at most three times the common product degree.
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Graph Singmaster.Products Slot MvPolynomial
open Singmaster.Pair (Controlled)

variable {R K : Type*} [CommRing R] [CommRing K] {p M A B c : ℕ}

theorem concatenate (n m : ℕ) (x : R) : P (n+m) x = P n x * P m (x-n) := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [← Nat.add_assoc, extend, ih, extend m, Nat.cast_add]
    ring

/-- Vandermonde expansion expressed by closure under addition. -/
theorem expand_sum (x y : R) (n : ℕ) (G : R → Prop)
    (add : ∀ u v, G u → G v → G (u+v))
    (h : ∀ i j : ℕ, i+j=n → G (P i x * P j (y-x))) :
    G (P n y) := by
  induction n generalizing G with
  | zero => simpa [P] using h 0 0 rfl
  | succ n ih =>
    rw [extend]
    apply ih (fun z => G (z * (y-n)))
    · intro u v hu hv
      rw [add_mul]
      exact add _ _ hu hv
    intro i j hij
    have hz := add _ _ (h (i+1) j (by omega)) (h i (j+1) (by omega))
    convert hz using 1
    rw [extend, extend, ← hij, Nat.cast_add]
    ring

private theorem reduction (hM : A+B=M) (hc : c+A ≤ 2*M) {u v : Jet K}
    (hu : Row p M 1 u) (hv : Row p M 1 v) :
    ∃ I J : Jet K, Controlled p M M 3 0 I ∧ Controlled p M M 3 0 J ∧
      P (2*M) v ^ 2 = P M u * I + Collapse.second A B c u v * J := by
  rw [sq]
  refine expand_sum u v (2*M) (fun z => ∃ I J : Jet K,
    Controlled p M M 3 0 I ∧ Controlled p M M 3 0 J ∧
      z * P (2*M) v = P M u * I + Collapse.second A B c u v * J) ?_ ?_
  · rintro x y ⟨I,J,hI,hJ,h⟩ ⟨I',J',hI',hJ',h'⟩
    refine ⟨I+I', J+J', hI.plus hI', hJ.plus hJ', ?_⟩
    rw [add_mul,h,h']
    ring
  intro i j hij
  by_cases h : M ≤ i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hk := ((hu.shift M).product k).times ((hv.diff hu).product j)
    refine ⟨_, 0, (hk.times (hv.product (2*M))).control (by omega), Controlled.zero, ?_⟩
    rw [concatenate M]
    ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show B ≤ j by omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hc
  have hk := (hu.product i).times (((hv.diff hu).shift B).product k)
  have ht' := (hv.product c).times (((hv.shift c).shift A).product t)
  refine ⟨0, _, Controlled.zero, (hk.times ht').control (by omega), ?_⟩
  rw [ht, Nat.add_assoc c A, concatenate c, concatenate A, concatenate B]
  unfold Collapse.second
  ring

theorem square (p : ℕ) (hM : A+B=M) (hc : c+A ≤ 2*M) :
    ∃ I J : Jet K, Controlled p M M 3 0 I ∧ Controlled p M M 3 0 J ∧
      q₂ p (2*M) ^ 2 = q₁ p M * I + Collapse.rhs p A B c * J :=
  reduction hM hc (Row.xBase p M) (Row.yBase p M)

/-- Transfer the square over every ring satisfying the graph condition. -/
theorem square_graph (p : ℕ) [Fact p.Prime] [CharP K p] [Nontrivial K]
    (hM : A+B=M) (hc : c+A ≤ 2*M) :
    ∃ Z : Jet K, Controlled p M M 3 1 Z ∧
      ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), Collapse.OnGraph p M A B c ψ →
        ψ (v₁ p * q₂ p (2*M) ^ 2) = ψ (Z * q₁ p M) := by
  obtain ⟨I,J,hI,hJ,he⟩ := square (K := K) p hM hc
  have h₁ : Controlled p M M 0 1 (v₁ p : Jet K) := by
    simpa using Controlled.vFirst (K := K) p M M 1
  have h₂ : Controlled p M M 0 1 (v₂ p : Jet K) := by
    simpa using Controlled.vSecond (K := K) p M M 1
  refine ⟨_, (h₁.times hI).plus (h₂.times hJ), ?_⟩
  intro R _ _ ψ hψ
  rw [he, mul_add, ← mul_assoc (v₁ p) (Collapse.rhs p A B c),
    map_add, map_mul ψ (v₁ p * _), hψ.cross]
  simp only [map_mul, map_add]
  ring

end Singmaster.MixedPair
