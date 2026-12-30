module

public import Pascal.MixedPair.Rows

/-!
# Splitting by the sum of the two triangular product exponents

When the sum reaches D, the graph relation transfers the second product to
the first one. Multiplication by a common power of the first quotient
makes the transfer polynomial over every test ring.
-/

@[expose] public section

namespace Singmaster.MixedPair

open Singmaster.Contact Singmaster.Graph Slot MvPolynomial
open Singmaster.Pair (Controlled Size index_bound)

variable {K : Type*} [CommRing K] {p M A B c N D : ℕ} [Fact p.Prime] [CharP K p]

/-- The low part remains in the two input bases. -/
def Split (p M A B c N D : ℕ) [Fact p.Prime] [CharP K p] (T : Jet K) : Prop :=
  ∃ J L : Jet K, Controlled p M M (D+1) 0 J ∧ Controlled p M M (2+N+N) N L ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), Collapse.OnGraph p M A B c ψ →
      ψ (v₁ p ^N * T) = ψ (v₁ p ^N * J + q₁ p M ^D * L)

namespace Split

theorem zero : Split p M A B c N D (0 : Jet K) :=
  ⟨0, 0, Controlled.zero, Controlled.zero, by intros; simp⟩

theorem plus {T U : Jet K} (ht : Split p M A B c N D T) (hu : Split p M A B c N D U) :
    Split p M A B c N D (T+U) := by
  obtain ⟨J,L,hA,hL,he⟩ := ht
  obtain ⟨J',L',hA',hL',he'⟩ := hu
  refine ⟨J+J', L+L', hA.plus hA', hL.plus hL', ?_⟩
  intro R _ _ ψ hψ
  rw [mul_add, map_add, he ψ hψ, he' ψ hψ, ← map_add, mul_add, mul_add, add_add_add_comm]

theorem sum {ι : Type*} {s : Finset ι} {T : ι → Jet K}
    (h : ∀ i ∈ s, Split p M A B c N D (T i)) : Split p M A B c N D (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact plus (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Nontrivial K]

theorem term (hM : A+B = M) {i l : ℕ} {T : Jet K} (hi : i ≤ N) (hl : l ≤ N)
    (h : Controlled p M M 2 0 T) :
    Split p M A B c N D (T * (q₁ p M ^ i * Collapse.rhs p A B c ^ l)) := by
  by_cases hD : i+l < D
  · have H := h.times ((Controlled.first_power p M M i).times
      (Row.second_power p c l hM))
    exact ⟨_, 0, H.mono (by omega) le_rfl, Controlled.zero, by intros; simp⟩
  have hV := (Controlled.vFirst (K := K) p M M (N-l)).times
    (Controlled.vSecond p M M l)
  have hL := h.times (hV.times (Controlled.first_power p M M (i+l-D)))
  refine ⟨0, _, Controlled.zero, hL.mono (by omega) (by omega), ?_⟩
  intro R _ _ ψ hψ
  have he := hψ.cross
  simp only [map_mul] at he
  simp only [mul_zero, zero_add, map_mul, map_pow]
  rw [mul_left_comm _ (ψ T), Products.move_power he hl (le_of_not_gt hD), mul_left_comm (ψ T)]

omit [Fact p.Prime] [CharP K p] [Nontrivial K] in
private theorem monomial_rows {T : Jet K} (h : Controlled p M M N 0 T)
    (i : Increment →₀ ℕ) (hi : i ∈ T.support) (c : K) :
    monomial i c = C c * (X (.inl x)^i (.inl x) * X (.inl y)^i (.inl y)) := by
  have hzero (s : Increment) (hx : s ≠ .inl x) (hy : s ≠ .inl y) : i s = 0 := by
    have hz := (monomial_le_degreeOf s hi).trans (Size.side h s hx hy)
    simpa using hz
  have hz := hzero (.inl z) (by simp) (by simp)
  have hw := hzero (.inl w) (by simp) (by simp)
  have hv (t) := hzero (.inr t) (by simp) (by simp)
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, slot_univ]
  simp [hz, hw, hv]

/-- Split a multiplier supported in the two base variables. -/
theorem of_control {T : Jet K} (hm : 0 < M) (hM : A+B = M)
    (h : Controlled p M M N 0 T) : Split p M A B c N D T := by
  have hp := (Fact.out : p.Prime).pos
  rw [← support_sum_monomial_coeff T]
  apply sum
  intro i hi
  rw [monomial_rows h i hi]
  refine expand_pair (c := c) hp hm hM _ _ _ (Split p M A B c N D) zero (fun _ _ => plus) ?_
  intro a j r l k s hj hr hk hs hlen
  have hxy : i (.inl x) + i (.inl y) ≤ N*M*p := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [add_mul]
    exact (Size.row h i hi).trans_eq (by ring)
  have hsum := hlen.trans hxy
  have h₁ := index_bound hp hm ((Nat.le_add_right _ _).trans hsum)
  have h₂ := index_bound hp hm ((Nat.le_add_left _ _).trans hsum)
  have H := term (D := D) (c := c) hM h₁ h₂ (Row.residual A c hj hr hk hs (T.coeff i))
  convert H using 1
  unfold Pair.piece strip q₁ Collapse.rhs
  rw [mul_mul_mul_comm, mul_assoc (C _)]

end Split

end Singmaster.MixedPair
