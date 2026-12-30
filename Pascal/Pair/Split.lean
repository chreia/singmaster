module

public import Pascal.Pair.Atoms

/-!
# Splitting by the sum of the two product exponents

When the sum reaches D, the graph relation transfers the second product to
the first one. Multiplication by a common power of the first quotient
makes the transfer polynomial over every test ring.
-/

@[expose] public section

namespace Singmaster.Pair

open Singmaster.Contact Singmaster.Graph Slot MvPolynomial

variable {K : Type*} [CommRing K] {p m n B D : ℕ} [Fact p.Prime] [CharP K p]

/-- The low part remains in the two input bases. -/
def Split (p m n B D : ℕ) [Fact p.Prime] [CharP K p] (T : Jet K) : Prop :=
  ∃ A L : Jet K, Controlled p m n (D+1) 0 A ∧ Controlled p m n (2+(B-D)) B L ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), OnGraph p m n ψ →
      ψ (v₁ p ^B * T) = ψ (v₁ p ^B * A + q₁ p m ^D * L)

namespace Split

theorem zero : Split p m n B D (0 : Jet K) :=
  ⟨0, 0, Controlled.zero, Controlled.zero, by intros; simp⟩

theorem plus {T U : Jet K} (ht : Split p m n B D T) (hu : Split p m n B D U) :
    Split p m n B D (T+U) := by
  obtain ⟨A,L,hA,hL,he⟩ := ht
  obtain ⟨A',L',hA',hL',he'⟩ := hu
  refine ⟨A+A', L+L', hA.plus hA', hL.plus hL', ?_⟩
  intro R _ _ ψ hψ
  rw [mul_add, map_add, he ψ hψ, he' ψ hψ, ← map_add, mul_add, mul_add, add_add_add_comm]

theorem sum {ι : Type*} {s : Finset ι} {T : ι → Jet K}
    (h : ∀ i ∈ s, Split p m n B D (T i)) : Split p m n B D (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact plus (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Nontrivial K]

theorem term {i l : ℕ} {T : Jet K} (hi : i+l ≤ B)
    (h : Controlled p m n 2 0 T) :
    Split p m n B D (T * (q₁ p m ^ i * q₂ p n ^ l)) := by
  by_cases hD : i+l < D
  · have H := h.times ((Controlled.first_power p m n i).times
      (Controlled.second_power p m n l))
    exact ⟨_, 0, H.mono (by omega) le_rfl, Controlled.zero, by intros; simp⟩
  have hV := (Controlled.vFirst (K := K) p m n (B-l)).times
    (Controlled.vSecond p m n l)
  have hL := h.times (hV.times (Controlled.first_power p m n (i+l-D)))
  refine ⟨0, _, Controlled.zero, hL.mono (by omega) (by omega), ?_⟩
  intro R _ _ ψ hψ
  have he := hψ.cross
  simp only [map_mul] at he
  simp only [mul_zero, zero_add, map_mul, map_pow]
  rw [mul_left_comm _ (ψ T), Products.move_power he (by omega : l ≤ B) (le_of_not_gt hD), mul_left_comm (ψ T)]

omit [Fact p.Prime] [CharP K p] [Nontrivial K] in
private theorem monomial_rows {T : Jet K} (h : Controlled p m n B 0 T)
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

/-- The simultaneous expansion applies to every multiplier involving only
the two input bases. -/
theorem of_control {T : Jet K} (hm : 0 < m) (hn : 0 < n)
    (h : Controlled p m n B 0 T) : Split p m n B D T := by
  have hp := (Fact.out : p.Prime).pos
  rw [← support_sum_monomial_coeff T]
  apply sum
  intro i hi
  rw [monomial_rows h i hi]
  refine expand_pair hp hm hn _ _ _ (Split p m n B D) zero (fun _ _ => plus) ?_
  intro a j r l k s hj hr ha hk hs hl
  have hx : a*m*p ≤ i (.inl x) :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans ha)
  have hy : l*n*p ≤ i (.inl y) :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans hl)
  have hs' : a+l ≤ B := by
    apply Nat.le_of_mul_le_mul_right _ hp
    apply Nat.le_of_mul_le_mul_right _ hm
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = a*m*p*n + l*n*p*m := by ring
      _ ≤ i (.inl x)*n + i (.inl y)*m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)
      _ ≤ _ := Size.row h i hi
  have H := term (D := D) hs' (Controlled.residual hj hr hk hs (T.coeff i))
  convert H using 1
  unfold piece q₁ q₂
  rw [mul_mul_mul_comm, mul_assoc (C _)]

end Split

end Singmaster.Pair
