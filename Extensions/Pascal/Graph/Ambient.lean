module

public import Pascal.Graph.Local

/-!
# Coordinates and graph equation for the replacement

The left copy of Slot gives the two original Witt pairs. The right copy
gives the two quotient pairs. The width at a base coordinate is its interval
length times p, with length one for the quotients. Positive slots have width one.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Singmaster.Products Slot MvPolynomial

variable {p m n : ℕ} {K R : Type*} [CommRing K] [CommRing R]

noncomputable def xW (p : ℕ) : W p (Jet K) := ⟨X (.inl x), X (.inl z)⟩
noncomputable def yW (p : ℕ) : W p (Jet K) := ⟨X (.inl y), X (.inl w)⟩
noncomputable def uW (p : ℕ) : W p (Jet K) := ⟨X (.inr x), X (.inr z)⟩
noncomputable def vW (p : ℕ) : W p (Jet K) := ⟨X (.inr y), X (.inr w)⟩

noncomputable def q₁ (p m : ℕ) : Jet K := P m ((X (.inl x))^p)
noncomputable def q₂ (p n : ℕ) : Jet K := P n ((X (.inl y))^p)
noncomputable def v₁ (p : ℕ) : Jet K := X (.inr x)^p
noncomputable def v₂ (p : ℕ) : Jet K := X (.inr y)^p

def dx (i : Increment) : ℕ := if i = Sum.inl x then 1 else 0
def dy (i : Increment) : ℕ := if i = Sum.inl y then 1 else 0
def dv (i : Increment) : ℕ := if i = Sum.inr x ∨ i = Sum.inr y then 1 else 0
def pos (i : Increment) : ℕ :=
  if i = Sum.inl z ∨ i = Sum.inl w ∨ i = Sum.inr z ∨ i = Sum.inr w then 1 else 0

def size (m n : ℕ) (i : Increment) : ℕ := m * dx i + n * dy i + dv i

def width (p m n : ℕ) (i : Increment) : ℕ := p * size m n i + pos i

theorem width_cases (p m n : ℕ) :
    width p m n (.inl x) = p*m ∧ width p m n (.inl y) = p*n ∧
    width p m n (.inr x) = p ∧ width p m n (.inr y) = p ∧
    width p m n (.inl z) = 1 ∧ width p m n (.inl w) = 1 ∧
    width p m n (.inr z) = 1 ∧ width p m n (.inr w) = 1 := by
  simp [width, size, dx, dy, dv, pos]

theorem atRows_eq_rename (p : ℕ) (F : Poly K) :
    atRows C (xW p) (yW p) F = rename Sum.inl F := by
  have he : (atRows C (xW p) (yW p) : Poly K →+* Jet K) =
      (rename Sum.inl).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [atRows]
    · intro s
      cases s <;> simp [atRows, rows, xW, yW, point]
  exact DFunLike.congr_fun he F

variable [Fact p.Prime] [CharP K p]

def OnGraph (p m n : ℕ) [Fact p.Prime] [CharP K p] [CharP R p]
    (ψ : Jet K →+* R) : Prop :=
  Small (W.map ψ (uW p) * P n (W.map ψ (yW p)) -
    W.map ψ (vW p) * P m (W.map ψ (xW p)))

theorem OnGraph.cross [CharP R p] {ψ : Jet K →+* R} (h : OnGraph p m n ψ) :
    ψ (v₁ p * q₂ p n) = ψ (v₂ p * q₁ p m) := by
  have he := Small.frobenius h
  have hp (r : ℕ) (u : W p R) : (P r u).lo = P r u.lo := map_P W.base r u
  simp only [W.mul_lo, hp, W.map_lo, xW, yW, uW, vW, mul_pow] at he
  simp only [v₁, v₂, q₁, q₂, map_mul, map_P, map_pow]
  have hP (r : ℕ) (a : R) : P r (a^p) = P r a ^ p :=
    (map_P (frobenius R p) r a).symm
  rw [hP,hP]
  exact he

def Replacement (p m n : ℕ) [Fact p.Prime] [CharP K p] (F : Poly K) : Prop :=
  ∃ L : Jet K,
    (∀ i, degreeOf i L ≤ 100000 * width p m n i) ∧
    ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), OnGraph p m n ψ →
      ψ (v₁ p ^ 7164 * rename Sum.inl F) = ψ (q₁ p m ^ 382 * L)

end Singmaster.Graph

