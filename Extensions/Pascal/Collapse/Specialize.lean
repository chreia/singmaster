module

public import Pascal.Collapse.Vectors
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots

/-!
# A univariate test at a root of the first row

The large parameter D separates the small y powers and powers of the
second row from the upper exponents. At a root of the first row, the
determinant contributes p powers of the second row and one upper power.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Products Singmaster.Graph Slot Polynomial

variable {K : Type*} [Field K] {p h : ℕ}

/-- A simultaneous upper bound and coefficient, allowing a zero top coefficient. -/
structure Top (f : K[X]) (n : ℕ) (c : K) : Prop where
  degree : f.natDegree ≤ n
  coeff : f.coeff n = c

namespace Top

variable {f g : K[X]} {n m : ℕ} {a b : K}

theorem times (hf : Top f n a) (hg : Top g m b) : Top (f*g) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hf.degree hg.degree), by
    rw [coeff_mul_add_eq_of_natDegree_le hf.degree hg.degree, hf.coeff, hg.coeff]⟩

theorem power (hf : Top f n a) (m : ℕ) : Top (f^m) (m*n) (a^m) :=
  ⟨natDegree_pow_le_of_le m hf.degree, by rw [coeff_pow_of_natDegree_le hf.degree, hf.coeff]⟩

theorem minus (hf : Top f n a) : Top (-f) n (-a) :=
  ⟨by rw [natDegree_neg]; exact hf.degree, by rw [coeff_neg,hf.coeff]⟩

theorem const (a : K) : Top (C a) 0 a := ⟨by simp, by simp⟩

theorem variable_pow (m : ℕ) : Top (X ^ m : K[X]) m 1 :=
  ⟨natDegree_X_pow_le m, coeff_X_pow_self _⟩

theorem indeterminate : Top (X : K[X]) 1 1 := by simpa using variable_pow (K := K) 1

theorem plus_const (hf : Top f n a) (hn : 0 < n) (v : K) : Top (f+C v) n a := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hf.degree (by simp)), ?_⟩
  rw [coeff_add, hf.coeff, coeff_C, ite_eq_right hn.ne', add_zero]

theorem sub_const (hf : Top f n a) (hn : 0 < n) (v : K) : Top (f-C v) n a := by
  rw [sub_eq_add_neg, ← map_neg]
  exact hf.plus_const hn _

theorem falling {f : K[X]} (hf : Top f 1 1) (n : ℕ) : Top (P n f) n 1 := by
  induction n with
  | zero => simpa [P] using (const (1 : K))
  | succ n ih =>
    rw [P, Finset.prod_range_succ, ← P, ← C_eq_natCast]
    simpa only [one_mul] using ih.times (hf.sub_const (by decide) (n : K))

end Top

/-- Specialize the base of X, and translate its upper variable by the
upper coordinate of the same Witt point. -/
noncomputable def site (D : ℕ) (t : W p K) : Poly K →+* K[X] :=
  MvPolynomial.eval₂Hom C (point (C t.lo) X (C t.hi + X^D) (X^(3200*D)))

/-- At a suitable point the base of the first row vanishes, its upper
coordinate has nonzero leading term, and the second base row is monic. -/
structure Good (h : ℕ) (L N : W p (Poly K)) (t : W p K) (u : K) : Prop where
  vanish : site (gap p h) t L.lo = 0
  upper : Top (site (gap p h) t L.hi) (gap p h) u
  nz : u ≠ 0
  other : Top (site (gap p h) t N.lo) h 1

namespace Good

variable {L N : W p (Poly K)} {t : W p K} {u : K}

theorem determinant (ht : Good h L N t u) (hp : 0 < p) :
    Top (site (gap p h) t (det L N)) (p*h+gap p h) (-u) := by
  rw [det, map_sub, map_mul, map_mul, map_pow, map_pow, ht.vanish, zero_pow hp.ne',
    zero_mul, zero_sub]
  simpa only [one_pow, one_mul] using ((ht.other.power p).times ht.upper).minus

theorem term (ht : Good h L N t u) (hp : 0 < p) (s : Label p h) (v : K) :
    Top (site (gap p h) t (tail L N s v)) s.frequency (v*t.lo^s.i*(-u)^s.k) := by
  have hD : 0 < gap p h := by
    have hh := Nat.zero_lt_of_lt s.hi
    unfold gap
    positivity
  have hdet := ht.determinant hp
  have hz : Top (C t.hi + X^gap p h) (gap p h) 1 := by
    rw [add_comm]
    exact (Top.variable_pow _).plus_const hD _
  have hb := (((((((Top.const v).times (hdet.power s.k)).times (ht.other.power s.b)).times
      ((Top.const t.lo).power s.i)).times (Top.indeterminate.power s.j)).times
      (hz.power s.u)).times ((Top.variable_pow (K := K) (3200*gap p h)).power s.v))
  simp only [tail, map_mul, map_pow, site, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    point] at hb ⊢
  convert hb using 1
  · unfold Label.frequency Label.level
    ring
  · ring

end Good

end Singmaster.Collapse
