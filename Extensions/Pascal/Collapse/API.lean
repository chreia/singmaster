module

public import Pascal.Graph.Ambient

/-!
# A single determinant condition for three falling factorials

The right-hand product has one factor in Y and a second in the difference
Y-X. Only the first row is used as a marked divisor.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Products Singmaster.Graph Slot MvPolynomial

variable {p : ℕ} {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]

def second (A B c : ℕ) (x y : R) := P A (y - (c : R)) * P B (y-x)

theorem map_second (φ : R →+* S) (A B c : ℕ) (x y : R) :
    φ (second A B c x y) = second A B c (φ x) (φ y) := by
  simp only [second, map_P, map_mul, map_sub, map_natCast]

def det (L N : W p R) : R := L.lo^p * N.hi - N.lo^p * L.hi

noncomputable def rowX (p : ℕ) : W p (Poly K) := ⟨X x,X z⟩
noncomputable def rowY (p : ℕ) : W p (Poly K) := ⟨X y,X w⟩

noncomputable def bigP (p M l : ℕ) [Fact p.Prime] [CharP K p] : W p (Poly K) :=
  P (M+3*l) (rowX p + ((3*l : ℕ) : W p (Poly K)))

noncomputable def bigQ (p A B c l : ℕ) [Fact p.Prime] [CharP K p] : W p (Poly K) :=
  P (A+l) (rowY p - (c : W p (Poly K)) + (l : W p (Poly K))) *
    P (B+2*l) (rowY p - rowX p + (l : W p (Poly K)))

/-- Finite linear combinations of determinant terms and high product terms. -/
inductive Built (h : ℕ) (L N : W p (Poly K)) : Poly K → Prop where
  | zero : Built h L N 0
  | add {f g} : Built h L N f → Built h L N g → Built h L N (f+g)
  | term (value : K) (k a b i j u v : ℕ) (hk : k ≤ 200) (hab : a+b ≤ 600*p)
      (hmin : 400*p ≤ a+b+2*p*k) (hi : i < h) (hj : j < h)
      (hu : u < 3200) (hv : v < 3200) :
      Built h L N (C value * det L N ^ k * L.lo ^ a * N.lo ^ b *
        X x ^ i * X y ^ j * X z ^ u * X w ^ v)

noncomputable def rhs (p A B c : ℕ) : Jet K :=
  second A B c ((X (.inl x))^p) ((X (.inl y))^p)

def OnGraph (p M A B c : ℕ) [Fact p.Prime] [CharP K p] [CharP R p]
    (ψ : Jet K →+* R) : Prop :=
  Small (W.map ψ (uW p) * second A B c (W.map ψ (xW p)) (W.map ψ (yW p)) -
    W.map ψ (vW p) * P M (W.map ψ (xW p)))

def Replacement (p M A B c : ℕ) [Fact p.Prime] [CharP K p] (F : Poly K) : Prop :=
  ∃ L : Jet K,
    (∀ i, degreeOf i L ≤ 100000 * width p M M i) ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), OnGraph p M A B c ψ →
      ψ (v₁ p ^ 7164 * rename Sum.inl F) = ψ (q₁ p M ^ 382 * L)

theorem OnGraph.cross {M A B c : ℕ} [Fact p.Prime] [CharP K p] [CharP R p]
    {ψ : Jet K →+* R} (h : OnGraph p M A B c ψ) :
    ψ (v₁ p * rhs p A B c) = ψ (v₂ p * q₁ p M) := by
  have he := Small.frobenius h
  have hp (r : ℕ) (u : W p R) : (P r u).lo = P r u.lo := map_P W.base r u
  have hq (u v : W p R) : (second A B c u v).lo = second A B c u.lo v.lo :=
    map_second W.base A B c u v
  simp only [W.mul_lo, hp, hq, W.map_lo, xW, yW, uW, vW, mul_pow] at he
  simp only [v₁, v₂, q₁, rhs, map_mul, map_P, map_second, map_pow]
  have hP (r : ℕ) (a : R) : P r (a^p) = P r a ^ p :=
    (map_P (frobenius R p) r a).symm
  have hQ (a b : R) : second A B c (a^p) (b^p) = second A B c a b ^ p :=
    (map_second (frobenius R p) A B c a b).symm
  rw [hQ,hP]
  exact he

end Singmaster.Collapse

