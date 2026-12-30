module

public import Pascal.Pair.Bounds

/-!
# Weights of the basic factors and incomplete products
-/

@[expose] public section

namespace Singmaster.Pair

open Singmaster.Contact Singmaster.Graph Slot MvPolynomial

variable {K : Type*} [CommRing K] {p m n j r : ℕ}

namespace Size

private theorem var (p m n B d : ℕ) (a : Increment)
    (hr : (if a = .inl x then n else 0) + (if a = .inl y then m else 0) ≤ d)
    (hs : a ≠ .inl x → a ≠ .inl y → 1 ≤ B * width p m n a) :
    Size p m n d B (X a : Jet K) := by
  have ht (i) (hi : i ∈ (X a : Jet K).support) : i = Finsupp.single a 1 :=
    Finset.mem_singleton.mp
      (support_monomial_subset (s := Finsupp.single a 1) (a := (1 : K)) hi)
  constructor
  · intro i hi
    rw [ht i hi]
    simp only [Finsupp.single_apply, ite_mul, one_mul, zero_mul]
    exact hr
  · intro s hx hy
    apply degreeOf_le_iff.mpr
    intro i hi
    rw [ht i hi, Finsupp.single_apply]
    split
    next eq => subst a; exact hs hx hy
    next => exact Nat.zero_le _

theorem xBase (p m n : ℕ) : Size p m n n 0 (X (.inl x) : Jet K) :=
  var _ _ _ _ _ _ (by simp) (by simp)

theorem yBase (p m n : ℕ) : Size p m n m 0 (X (.inl y) : Jet K) :=
  var _ _ _ _ _ _ (by simp) (by simp)

theorem xPrefix (hj : j < m) (hr : r < p) (n : ℕ) :
    Size p m n (1*p*m*n) 0
      ((X (.inl x) : Jet K)^r * Products.P j (X (.inl x)^p)) := by
  have hx := xBase (K := K) p m n
  refine ((hx.power r).times ((hx.power p).product j)).mono ?_ (by simp)
  have le := Nat.mul_le_mul_right p (show j+1 ≤ m from hj)
  rw [Nat.succ_mul] at le
  rw [← mul_assoc j p n, ← add_mul, one_mul, mul_comm p m]
  exact Nat.mul_le_mul_right _ (by omega)

theorem yPrefix (hj : j < n) (hr : r < p) (m : ℕ) :
    Size p m n (1*p*m*n) 0
      ((X (.inl y) : Jet K)^r * Products.P j (X (.inl y)^p)) := by
  have hy := yBase (K := K) p m n
  refine ((hy.power r).times ((hy.power p).product j)).mono ?_ (by simp)
  have le := Nat.mul_le_mul_right p (show j+1 ≤ n from hj)
  rw [Nat.succ_mul] at le
  rw [← mul_assoc j p m, ← add_mul, one_mul, mul_right_comm p m n, mul_comm p n]
  exact Nat.mul_le_mul_right _ (by omega)

end Size

namespace Controlled

theorem first (p m n : ℕ) : Controlled p m n 1 0 (q₁ p m : Jet K) :=
  (((Size.xBase p m n).power p).product m).mono (by exact le_of_eq (by ring)) (by simp)

theorem second (p m n : ℕ) : Controlled p m n 1 0 (q₂ p n : Jet K) :=
  (((Size.yBase p m n).power p).product n).mono (by exact le_of_eq (by ring)) (by simp)

theorem first_power (p m n D : ℕ) : Controlled p m n D 0 ((q₁ p m : Jet K)^D) := by
  simpa using (first (K := K) p m n).power D

theorem second_power (p m n D : ℕ) : Controlled p m n D 0 ((q₂ p n : Jet K)^D) := by
  simpa using (second (K := K) p m n).power D

private theorem aux_var [Nontrivial K] (p m n : ℕ) (a : Slot) (h : width p m n (.inr a) = p) :
    Controlled p m n 0 1 ((X (.inr a) : Jet K)^p) := by
  have hs (i) (hi : i ∈ ((X (.inr a) : Jet K)^p).support) :
      i = Finsupp.single (.inr a) p := by
    rwa [support_X_pow, Finset.mem_singleton] at hi
  constructor
  · intro i hi
    simp [hs i hi]
  · intro s _ _
    apply degreeOf_le_iff.mpr
    intro i hi
    rw [hs i hi, Finsupp.single_apply]
    split
    next he => subst s; simp [h]
    next => exact Nat.zero_le _

theorem vFirst [Nontrivial K] (p m n b : ℕ) : Controlled p m n 0 b ((v₁ p : Jet K)^b) := by
  simpa [v₁] using (aux_var (K := K) p m n x (width_cases p m n).2.2.1).power b

theorem vSecond [Nontrivial K] (p m n b : ℕ) : Controlled p m n 0 b ((v₂ p : Jet K)^b) := by
  simpa [v₂] using (aux_var (K := K) p m n y (width_cases p m n).2.2.2.1).power b

theorem residual {k s : ℕ} (hj : j < m) (hr : r < p) (hk : k < n) (hs : s < p)
    (c : K) : Controlled p m n 2 0
      (C c * ((X (.inl x))^r * Products.P j (X (.inl x)^p) *
              ((X (.inl y))^s * Products.P k (X (.inl y)^p)))) := by
  have h₁ : Controlled p m n 1 0 (_ : Jet K) := Size.xPrefix hj hr n
  have h₂ : Controlled p m n 1 0 (_ : Jet K) := Size.yPrefix hk hs m
  exact (h₁.times h₂).scalar c

end Controlled

/-- Two representatives of the same graph jets. The first has small row weight,
and the second is divisible by the requisite power of the first row product. -/
def Paired (p m n D U : ℕ) [Fact p.Prime] [CharP K p] (Fa Fb : Jet K) : Prop :=
  Controlled p m n (D+373) U Fa ∧ Controlled p m n (2*U) U Fb ∧
    (∃ L, Fb = (q₁ p m)^(D+382) * L ∧ Controlled p m n U U L) ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R),
      OnGraph p m n ψ → ψ Fa = ψ Fb

end Singmaster.Pair
