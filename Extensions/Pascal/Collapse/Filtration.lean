module

public import Pascal.Collapse.Height

/-!
# Filtered expressions on the product graph

The generators record visible powers of the first product and of the small
graph error. Each increment counts twice its Witt weight. All coefficients
carry explicit degree bounds, including the two visible powers.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph MvPolynomial

structure Frame (p M : ℕ) (K : Type) [CommRing K] where
  G : W p (Jet K)
  E : W p (Jet K)

variable {K : Type} [CommRing K] {p M : ℕ}

/-- The first index is a lower bound on the vanishing order. The second is
an upper bound on all the coefficient costs. -/
inductive Cut (A : Frame p M K) (n k : ℕ) : Poly (Jet K) → Prop where
  | drop (f : Poly (Jet K))
      (hf : ∀ {R : Type} [CommRing R] (ψ : Jet K →+* R), ψ A.E.hi = 0 → ψ A.E.lo^p = 0 →
        MvPolynomial.map ψ f = 0) : Cut A n k f
  | atom (a b : ℕ) (d : Exponent) (q : Jet K) (l : ℕ)
      (hq : Height p M l q) (low : n ≤ a+b+2*cost (slotWeight p) d)
      (high : a*M+b*(2*M)+l ≤ k) :
      Cut A n k (monomial d (A.G.lo^a*A.E.lo^b*q))
  | add {f g : Poly (Jet K)} : Cut A n k f → Cut A n k g → Cut A n k (f+g)

namespace Cut

variable {A : Frame p M K} {f g : Poly (Jet K)} {n k m l : ℕ}

theorem zero (A : Frame p M K) (n k : ℕ) : Cut A n k 0 :=
  drop _ (fun _ _ _ => map_zero _)

theorem mono (hf : Cut A n k f) (hn : m ≤ n) (hk : k ≤ l) : Cut A m l f := by
  induction hf with
  | drop f h => exact drop f h
  | atom a b d q r hq low high => exact atom a b d q r hq (hn.trans low) (high.trans hk)
  | add _ _ h h' => exact h.add h'

theorem plus (hf : Cut A n k f) (hg : Cut A n k g) : Cut A n k (f+g) := hf.add hg

theorem mul (hf : Cut A n k f) (hg : Cut A m l g) : Cut A (n+m) (k+l) (f*g) := by
  induction hf with
  | drop f h =>
    apply drop
    intro R _ ψ he he'
    rw [map_mul,h ψ he he',zero_mul]
  | add _ _ h h' =>
    rw [add_mul]
    exact h.add h'
  | atom a b d q r hq low high =>
    induction hg with
    | drop g h =>
      apply drop
      intro R _ ψ he he'
      rw [map_mul,h ψ he he',mul_zero]
    | add _ _ h h' =>
      rw [mul_add]
      exact h.add h'
    | atom a' b' d' q' r' hq' low' high' =>
      have eq : cost (slotWeight p) (d+d') =
          cost (slotWeight p) d + cost (slotWeight p) d' := by
        simp only [cost, Finsupp.add_apply]
        ring
      rw [monomial_mul_monomial,
        show A.G.lo^a * A.E.lo^b * q * (A.G.lo^a' * A.E.lo^b' * q') =
          A.G.lo^(a+a') * A.E.lo^(b+b') * (q*q') by rw [pow_add,pow_add]; ac_rfl]
      refine atom _ _ _ _ _ (hq.mul hq') ?_ ?_
      · rw [eq]; omega
      · rw [Nat.add_mul, Nat.add_mul b]; omega

theorem ground (A : Frame p M K) {x : Jet K} (hc : Height p M k x) : Cut A 0 k (C x) := by
  simpa only [pow_zero, one_mul, monomial_zero'] using
    atom (A := A) (n := 0) (k := k) 0 0 0 x k hc (Nat.zero_le _) (by simp)

theorem const (A : Frame p M K) (x : K) : Cut A 0 0 (C (C x)) :=
  ground A (Height.const p M x)

theorem one (A : Frame p M K) : Cut A 0 0 1 := by
  simpa only [map_one] using const A 1

theorem nat (A : Frame p M K) (d : ℕ) : Cut A 0 0 (d : Poly (Jet K)) := by
  simpa only [map_natCast] using const A d

theorem neg (hf : Cut A n k f) : Cut A n k (-f) := by
  simpa using (const A (-1)).mul hf

theorem sub (hf : Cut A n k f) (hg : Cut A n k g) : Cut A n k (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pow (hf : Cut A n k f) (e : ℕ) : Cut A (e*n) (e*k) (f^e) := by
  induction e with
  | zero => simpa using one A
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {F : ι → Poly (Jet K)}
    (h : ∀ i ∈ s, Cut A n k (F i)) : Cut A n k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero A n k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem carrying (hf : Cut A n k f) (hg : Cut A n k g) :
    Cut A (p*n) (p*k) (carry p f g) := by
  unfold carry
  apply Cut.neg
  apply Cut.sum
  intro i hi
  have hip : i ≤ p := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  have h := ((hf.pow i).mul (hg.pow (p-i))).mul (nat A (p.choose i / p))
  rwa [Nat.add_zero, Nat.add_zero, ← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_of_le hip] at h

theorem var (A : Frame p M K) (i : Slot) : Cut A (2*slotWeight p i) 0 (X i) := by
  have hi : cost (slotWeight p) (Finsupp.single i 1) = slotWeight p i := by
    cases i <;> simp [cost]
  have h1 : Height p M 0 (1 : Jet K) := by
    simpa using Height.const p M (1 : K)
  have h := atom (A := A) (n := 2*slotWeight p i) (k := 0) 0 0
    (Finsupp.single i 1) 1 0 h1 (by rw [hi]; omega) (by simp)
  rw [← pow_one (X i : Poly (Jet K)), X_pow_eq_monomial]
  simpa only [pow_zero,one_mul] using h

theorem major (A : Frame p M K) : Cut A 1 M (C A.G.lo) := by
  have h1 : Height p M 0 (1 : Jet K) := by
    simpa using Height.const p M (1 : K)
  simpa only [pow_zero,pow_one,mul_one,monomial_zero'] using
    atom (A := A) (n := 1) (k := M) 1 0 0 1 0 h1 (by omega) (by simp)

theorem error (A : Frame p M K) : Cut A 1 (2*M) (C A.E.lo) := by
  have h1 : Height p M 0 (1 : Jet K) := by
    simpa using Height.const p M (1 : K)
  simpa only [pow_zero,pow_one,one_mul,mul_one,monomial_zero'] using
    atom (A := A) (n := 1) (k := 2*M) 0 1 0 1 0 h1 (by omega) (by simp)

theorem error_hi (A : Frame p M K) (n k : ℕ) : Cut A n k (C A.E.hi) := by
  apply drop
  intro R _ ψ h _
  rw [map_C, h, map_zero]

theorem error_pow (A : Frame p M K) (n k : ℕ) : Cut A n k (C A.E.lo ^ p) := by
  apply drop
  intro R _ ψ _ h
  rw [map_pow, map_C, ← map_pow, h, map_zero]

/-- Taking an increment coefficient loses twice its order and at most p
more units for the nilpotent error. The output is a fixed polynomial. -/
theorem extract (hf : Cut A n k f)
    (hG : Height p M M A.G.lo) (hE : Height p M (2*M) A.E.lo)
    (r : Exponent) (d : ℕ) (hr : d+p+2*cost (slotWeight p) r ≤ n) :
    ∃ L : Jet K, Height p M k L ∧
      ∀ {R : Type} [CommRing R] (ψ : Jet K →+* R), ψ A.E.hi = 0 → ψ A.E.lo^p = 0 →
        ψ (f.coeff r) = ψ (A.G.lo^d*L) := by
  have hzero : Height p M k (0 : Jet K) := by
    simpa using (Height.const p M (0 : K)).mono (Nat.zero_le k)
  induction hf with
  | drop f h =>
    refine ⟨0,hzero,?_⟩
    intro R _ ψ h₁ h₂
    rw [← coeff_map, h ψ h₁ h₂, mul_zero, map_zero]
    simp
  | add _ _ ih ih' =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨v,hv,h'⟩ := ih'
    refine ⟨u+v,hu.add hv,?_⟩
    intro R _ ψ h₁ h₂
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, map_add, h ψ h₁ h₂, h' ψ h₁ h₂]
  | atom a b i q t hq low high =>
    by_cases hi : i = r
    · subst i
      rcases le_or_gt p b with hb|hb
      · refine ⟨0,hzero,?_⟩
        intro R _ ψ _ h₂
        have hnil : ψ A.E.lo^b = 0 := by
          rw [show b = p+(b-p) by omega, pow_add,h₂,zero_mul]
        simp only [coeff_monomial, ite_true, map_mul, map_pow, hnil, mul_zero, zero_mul, map_zero]
      · have ha : d ≤ a := by omega
        refine ⟨A.G.lo^(a-d)*A.E.lo^b*q, ?_, ?_⟩
        · apply (((hG.pow _).mul (hE.pow _)).mul hq).mono
          exact (Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.mul_le_mul_right M (Nat.sub_le _ _)) _ ) _).trans high
        · intro R _ ψ _ _
          rw [coeff_monomial, ite_eq_left rfl, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le ha]
    · refine ⟨0,hzero,?_⟩
      intro R _ ψ _ _
      simp [coeff_monomial,hi]

end Singmaster.Collapse.Cut

