module

public import Pascal.Contact.Witt

/-!
# Row weights after translation

A support bound for any nonnegative integral weight vector persists under
substitution when each slot costs at most its original weight. This includes
the positive exponents separately and the joint row weight.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {K : Type*} [CommRing K]

def cost (θ : Point ℕ) (i : Exponent) : ℕ :=
  θ x * i x + (θ y * i y + (θ z * i z + θ w * i w))

def Cap (θ : Point ℕ) (d : ℕ) (f : Poly K) : Prop :=
  ∀ i ∈ f.support, cost θ i ≤ d

namespace Cap

variable {θ : Point ℕ} {a b : ℕ} {f g : Poly K}

theorem mono (hf : Cap θ a f) (h : a ≤ b) : Cap θ b f :=
  fun i hi => le_trans (hf i hi) h

theorem const (θ : Point ℕ) (r : K) : Cap θ 0 (C r) := by
  intro i hi
  have he : i = 0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := r) hi)
  simp [he, cost]

theorem var_bound (θ : Point ℕ) (s : Slot) : Cap θ (θ s) (X s : Poly K) := by
  intro i hi
  have he : i = Finsupp.single s 1 :=
    Finset.mem_singleton.mp (support_monomial_subset (s := Finsupp.single s 1) (a := (1 : K)) hi)
  cases s <;> simp [he, cost]

theorem plus (hf : Cap θ a f) (hg : Cap θ a g) : Cap θ a (f+g) := by
  intro i hi
  exact (Finset.mem_union.mp (support_add hi)).elim (hf i) (hg i)

theorem neg (hf : Cap θ a f) : Cap θ a (-f) := by
  intro i hi
  exact hf i (by rwa [support_neg] at hi)

theorem minus (hf : Cap θ a f) (hg : Cap θ a g) : Cap θ a (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.plus hg.neg

theorem times (hf : Cap θ a f) (hg : Cap θ b g) : Cap θ (a+b) (f*g) := by
  intro i hi
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  have h : cost θ (j+k) = cost θ j + cost θ k := by
    simp only [cost, Finsupp.add_apply]
    ring
  rw [h]
  exact Nat.add_le_add (hf _ hj) (hg _ hk)

theorem power (hf : Cap θ a f) (n : ℕ) : Cap θ (a*n) (f^n) := by
  induction n with
  | zero => simpa using const θ (1 : K)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.times hf

theorem sum {I : Type*} {s : Finset I} {F : I → Poly K}
    (h : ∀ i ∈ s, Cap θ a (F i)) : Cap θ a (∑ i ∈ s, F i) := by
  intro j hj
  obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp (support_sum hj)
  exact h i hi j hij

theorem subst (hf : Cap θ a f) {t : Point (Poly K)}
    (ht : ∀ s, Cap θ (θ s) (t s)) :
    Cap θ a (eval₂Hom C t f) := by
  conv_rhs => rw [← support_sum_monomial_coeff f, map_sum]
  apply Cap.sum
  intro i hi
  rw [monomial_eval]
  have h := (const θ (f.coeff i)).times
    (((ht x).power (i x)).times (((ht y).power (i y)).times
      (((ht z).power (i z)).times ((ht w).power (i w)))))
  rw [Nat.zero_add] at h
  exact h.mono (hf i hi)

theorem carry_bound (p : ℕ) (θ : Point ℕ) (r : K) (s : Slot) :
    Cap θ (θ s*p) (carry p (C r) (X s) : Poly K) := by
  unfold carry
  apply Cap.neg
  apply Cap.sum
  intro i _
  have h := (((const θ r).power i).times
    ((var_bound (K := K) θ s).power (p-i))).times
    (const θ ((p.choose i / p : ℕ) : K))
  rw [map_natCast, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h
  exact h.mono (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem translated (hf : Cap θ a f) (p : ℕ) (u : Point K)
    (hz : θ x*p ≤ θ z) (hw : θ y*p ≤ θ w) : Cap θ a (translate p u f) := by
  apply hf.subst
  have h (s : Slot) : Cap θ (θ s) (C (u s) + X s : Poly K) :=
    ((const θ (u s)).mono (Nat.zero_le _)).plus (var_bound θ s)
  intro i
  cases i with
  | x => exact h x
  | y => exact h y
  | z => exact (h z).plus ((carry_bound p θ (u x) x).mono hz)
  | w => exact (h w).plus ((carry_bound p θ (u y) y).mono hw)

end Cap

theorem bounds_caps {p m n : ℕ} {f : Poly K} :
    Bounds p m n f ↔ Cap (point 0 0 1 0) 3199 f ∧ Cap (point 0 0 0 1) 3199 f ∧
      Cap (point n m (n*p) (m*p)) (375*p*m*n) f := by
  have h (i : Exponent) : cost (point n m (n*p) (m*p)) i =
      (i x + p*i z)*n + (i y + p*i w)*m := by
    simp only [cost, point]
    ring
  simp only [Bounds, Cap, h, forall_and]
  simp [cost, point, Nat.lt_succ_iff]

theorem Bounds.translated {p m n : ℕ} {f : Poly K} (hf : Bounds p m n f) (u : Point K) :
    Bounds p m n (translate p u f) := by
  obtain ⟨hz,hw,h⟩ := bounds_caps.mp hf
  refine bounds_caps.mpr ⟨hz.translated p u ?_ ?_, hw.translated p u ?_ ?_,
    h.translated p u le_rfl le_rfl⟩ <;> simp [point]

theorem box_caps {a b : ℕ} {f : Poly K} :
    InBox (a+1) (b+1) f ↔ Cap (point 1 1 0 0) a f ∧ Cap (point 0 0 1 0) b f ∧
      Cap (point 0 0 0 1) b f := by
  simp [InBox, Cap, cost, point, forall_and]

end Singmaster.Contact

