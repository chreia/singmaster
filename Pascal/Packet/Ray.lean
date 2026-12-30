module

public import Pascal.Packet.Action
public import Pascal.Products.Interpolation

/-!
# Coefficient bounds along a polynomial parameter

A parameter always carries weight one. An upper bound controls the
degree of a translated curve, and a lower bound controls the early
weight needed by each Taylor coefficient.
-/

@[expose] public section

namespace Singmaster.Packet

open Coord MvPolynomial
open Singmaster.Contact (carry)

abbrev Family (K : Type*) [CommRing K] := Poly (Polynomial K)

variable {K : Type*} [CommRing K] {p a b d : ℕ} {θ : Coord → ℕ}
  {F G : Family K} {up : Bool}

def Test (up : Bool) (k d : ℕ) : Prop := if up then k ≤ d else d ≤ k

def Ray (up : Bool) (θ : Coord → ℕ) (d : ℕ) (F : Family K) : Prop :=
  ∀ i n, (F.coeff i).coeff n ≠ 0 → Test up (weight θ i + n) d

namespace Ray

theorem mono (hf : Ray up θ a F) (h : Test up a b) : Ray up θ b F := by
  intro i n hi
  have hn := hf i n hi
  cases up <;> simp only [Test, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem zero (up : Bool) (θ : Coord → ℕ) (a : ℕ) : Ray up θ a (0 : Family K) := by
  intro i n hi
  simp at hi

theorem low_zero (θ : Coord → ℕ) (F : Family K) : Ray false θ 0 F :=
  fun _ _ _ => Nat.zero_le _

theorem const (up : Bool) (θ : Coord → ℕ) (r : K) :
    Ray up θ 0 (C (Polynomial.C r)) := by
  intro i n hi
  by_cases hx : 0 = i
  · subst i
    by_cases hn : n = 0
    · simp [hn, Test]
    · simp [Polynomial.coeff_C, hn] at hi
  · simp [coeff_C, hx] at hi

theorem var (up : Bool) (θ : Coord → ℕ) (s : Coord) :
    Ray up θ (θ s) (X s : Family K) := by
  intro i n hi
  by_cases hx : Finsupp.single s 1 = i
  · subst i
    by_cases hn : n = 0
    · simp [hn, Test]
    · simp [Polynomial.coeff_one, hn] at hi
  · simp [coeff_X, hx] at hi

theorem parameter (up : Bool) (θ : Coord → ℕ) :
    Ray up θ 1 (C Polynomial.X : Family K) := by
  intro i n hi
  by_cases hx : 0 = i
  · subst i
    by_cases hn : 1 = n
    · subst n; simp [Test]
    · simp [Polynomial.coeff_X, hn] at hi
  · simp [coeff_C, hx] at hi

theorem plus (hf : Ray up θ a F) (hg : Ray up θ a G) : Ray up θ a (F+G) := by
  intro i n hi
  by_contra h
  have h1 : (F.coeff i).coeff n = 0 := Classical.byContradiction fun he => h (hf i n he)
  have h2 : (G.coeff i).coeff n = 0 := Classical.byContradiction fun he => h (hg i n he)
  simp [h1,h2] at hi

theorem neg (hf : Ray up θ a F) : Ray up θ a (-F) := by
  intro i n hi
  exact hf i n (by simpa using hi)

theorem sum {I : Type*} {s : Finset I} {g : I → Family K}
    (h : ∀ i ∈ s, Ray up θ a (g i)) : Ray up θ a (∑ i ∈ s, g i) := by
  intro i n hi
  rw [coeff_sum, ← Polynomial.lcoeff_apply, map_sum] at hi
  obtain ⟨j,hj,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact h j hj i n he

theorem times (hf : Ray up θ a F) (hg : Ray up θ b G) : Ray up θ (a+b) (F*G) := by
  intro i n hi
  rw [coeff_mul, ← Polynomial.lcoeff_apply, map_sum] at hi
  obtain ⟨j,hj,hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul] at hj'
  obtain ⟨k,hk,hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
  have h1 := hf j.1 k.1 (left_ne_zero_of_mul hk')
  have h2 := hg j.2 k.2 (right_ne_zero_of_mul hk')
  rw [← Finset.mem_antidiagonal.mp hj, weight_add, ← Finset.mem_antidiagonal.mp hk]
  cases up <;> simp only [Test, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega

theorem power (hf : Ray up θ a F) (r : ℕ) : Ray up θ (a*r) (F^r) := by
  induction r with
  | zero => simpa using const up θ (1 : K)
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.times hf

theorem carry_bound (hf : Ray up θ 1 F) (hg : Ray up θ 1 G) (p : ℕ) :
    Ray up θ p (carry p F G) := by
  unfold carry
  apply Ray.neg
  apply Ray.sum
  intro i hi
  have hip := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  have h := ((hf.power i).times (hg.power (p-i))).times
    (const up θ ((p.choose i / p : ℕ) : K))
  simpa only [Nat.one_mul, Nat.add_zero, Nat.add_sub_of_le hip, map_natCast] using h

theorem monomial_one {t : Coord → Family K} {η : Coord → ℕ}
    (h : ∀ s, Ray up θ (η s) (t s)) (i : Exp) :
    Ray up θ (weight η i) (eval₂Hom C t (monomial i 1)) := by
  rw [monomial_eval, map_one, one_mul]
  exact ((h x).power (i x)).times
    (((h y).power (i y)).times (((h z).power (i z)).times
      (((h u).power (i u)).times (((h v).power (i v)).times ((h w).power (i w))))))

end Ray

end Singmaster.Packet

