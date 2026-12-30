module

public import Pascal.Graph.Components

/-!
# Differential order in the common-factor chart

At order k, require divisibility by x^k in the chart and recursively
order k-1 for both invariant derivatives. The product rule gives
additive lower bounds. The first p coefficients in the y direction
then follow by induction on the order of differentiation.
-/

@[expose] public section

namespace Singmaster.Contact

open Slot MvPolynomial

variable {K R : Type*} [CommRing K] [CommRing R]

noncomputable def detPoly (p : ℕ) : Poly K := X x ^ p * X w - X y ^ p * X z

theorem eval_det (φ : K →+* R) (p : ℕ) (u : Point R) :
    eval₂Hom φ u (detPoly p) = u x ^ p * u w - u y ^ p * u z := by
  simp [detPoly]

theorem det_ne_zero [Nontrivial K] (p : ℕ) : (detPoly p : Poly K) ≠ 0 := by
  intro he
  have h := eval_det (RingHom.id K) p (point 1 0 0 1)
  rw [he] at h
  simp [point] at h

end Singmaster.Contact

noncomputable section
namespace Singmaster.Contact.Direct

open Slot MvPolynomial Elimination Singmaster.Graph
variable {p d e i j : ℕ} {K : Type*} [CommRing K] {a b : Slot} {f g : Poly K}

/-- Order at least the indicated index, including the two invariant derivatives recursively. -/
def Deep (p : ℕ) : ℕ → Poly K → Prop
  | 0, _ => True
  | d+1, f => X x ^ (d+1) ∣ rowSubst p f ∧
      ∀ a b, Row a b → Deep p d (D p a b f)

namespace Deep

theorem zero (p : ℕ) (f : Poly K) : Deep p 0 f := by trivial

theorem order (h : Deep p d f) : X x ^ d ∣ rowSubst p f := by
  cases d
  · simp
  exact h.1

theorem step (h : Deep p (d+1) f) (r : Row a b) : Deep p d (D p a b f) := h.2 _ _ r

theorem mono (h : Deep p d f) (he : e ≤ d) : Deep p e f := by
  induction e generalizing d f with
  | zero => exact zero _ _
  | succ e ih =>
    cases d with
    | zero => omega
    | succ d => exact ⟨(pow_dvd_pow _ he).trans h.order, fun _ _ hr => ih (h.step hr) (by omega)⟩

theorem plus (h : Deep p d f) (k : Deep p d g) : Deep p d (f+g) := by
  induction d generalizing f g with
  | zero => exact zero _ _
  | succ d ih =>
    refine ⟨by rw [map_add]; exact dvd_add h.order k.order, ?_⟩
    intro a b r
    rw [show D p a b (f+g) = D p a b f + D p a b g by simp only [D, map_add, mul_add]; ring]
    exact ih (h.step r) (k.step r)

theorem times (h : Deep p d f) (k : Deep p e g) : Deep p (d+e) (f*g) := by
  suffices aux : ∀ t i j, t = i+j → ∀ f g : Poly K, Deep p i f → Deep p j g → Deep p t (f*g) by
    exact aux _ _ _ rfl _ _ h k
  intro t
  induction t with
  | zero => exact fun _ _ _ _ _ _ _ => zero _ _
  | succ t ih =>
    intro i j he u v hu hv
    refine ⟨by rw [map_mul, he, pow_add]; exact mul_dvd_mul hu.order hv.order, ?_⟩
    intro a b r
    rw [D_mul]
    apply plus
    · cases i with
      | zero => exact ih 0 t (by omega) _ _ (zero _ _) (hv.mono (by omega))
      | succ i => exact ih i j (by omega) _ _ (hu.step r) hv
    · cases j with
      | zero => exact ih t 0 (by omega) _ _ (hu.mono (by omega)) (zero _ _)
      | succ j => exact ih i j (by omega) _ _ hu (hv.step r)

theorem power (h : Deep p d f) (i : ℕ) : Deep p (d*i) (f^i) := by
  induction i with
  | zero => simp [Deep]
  | succ i ih => rw [pow_succ, Nat.mul_succ]; exact ih.times h

theorem xVar (p : ℕ) : Deep p 1 (X x : Poly K) :=
  ⟨by simp [rowSubst, point], fun _ _ _ => zero _ _⟩

theorem yVar (p : ℕ) : Deep p 1 (X y : Poly K) :=
  ⟨by simp [rowSubst, point], fun _ _ _ => zero _ _⟩

theorem empty (p d : ℕ) : Deep p d (0 : Poly K) := by
  induction d with
  | zero => exact zero _ _
  | succ d ih => exact ⟨by simp, fun a b _ => by simpa [D] using ih⟩

theorem sum {ι : Type*} {S : Finset ι} {F : ι → Poly K}
    (h : ∀ i ∈ S, Deep p d (F i)) : Deep p d (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact empty _ _
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).plus
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem high (p : ℕ) (h : ∀ i ∈ f.support, d ≤ i x+i y) : Deep p d f := by
  conv_rhs => rw [← support_sum_monomial_coeff f]
  apply sum
  intro i hi
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), slot_univ]
  simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  have h₁ := (xVar (K := K) p).power (i x)
  have h₂ := (yVar (K := K) p).power (i y)
  simp only [Nat.one_mul] at h₁ h₂
  exact ((zero _ _).times (h₁.times (h₂.times (zero _ _)))).mono (by have := h i hi; omega)

theorem negative (h : Deep p d f) : Deep p d (-f) := by simpa using h.times (zero p (-1 : Poly K))

variable [Fact p.Prime] [CharP K p]

/-- The determinant becomes x^(2p) w. Each first derivative has base degree 2p-1. -/
theorem det (p : ℕ) [Fact p.Prime] [CharP K p] :
    Deep p (2*p) (detPoly p : Poly K) := by
  have hp := (Fact.out : p.Prime).pos
  rw [show 2*p = (2*p-1)+1 by omega]
  constructor
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*p)]
    simp only [detPoly, rowSubst, map_sub, map_mul, map_pow, eval₂Hom_X', point]
    refine ⟨X w, ?_⟩
    rw [mul_pow, two_mul, pow_add]
    ring
  intro a b r
  have h₁ := xVar (K := K) p
  have h₂ := yVar (K := K) p
  rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have he : D p x z (detPoly p : Poly K) = X x^(p-1) * X y^p := by
      simp [D, detPoly]
    rw [he]
    exact ((h₁.power (p-1)).times (h₂.power p)).mono (by omega)
  · have he : D p y w (detPoly p : Poly K) = -(X y^(p-1) * X x^p) := by
      simp [D, detPoly]
    rw [he]
    exact ((h₂.power (p-1)).times (h₁.power p)).negative.mono (by omega)

/-- Below order p the invariant Taylor coefficients are ordinary iterated derivatives
in the invariant frame, divided by units. -/
theorem directional {f : Poly (ZMod p)} (h : Deep p e f) (hi : 238*p+d ≤ e) (hd : d < p) :
    X x^(238*p) ∣ Graph.directional p d f := by
  induction d generalizing e f with
  | zero =>
    simpa [Graph.directional, invariant_zero] using (h.mono (show 238*p ≤ e by omega)).order
  | succ d ih =>
    rcases e with _ | e
    · omega
    have h' := ih (h.step (Or.inr ⟨rfl, rfl⟩ : Row y w)) (by omega) (by omega)
    change X x^(238*p) ∣ rowSubst p (invariantCoeff p (Finsupp.single y d) (D p y w f)) at h'
    rw [inv_step hd, map_mul, map_natCast] at h'
    have hc : (↑(d+1) : ZMod p) ≠ 0 :=
      (CharP.cast_eq_zero_iff _ p _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hd)
    have hu : IsUnit ((d+1 : ℕ) : Poly (ZMod p)) := by
      rw [← map_natCast (C : ZMod p →+* Poly (ZMod p))]
      exact (isUnit_iff_ne_zero.mpr hc).map C
    change X x^(238*p) ∣ rowSubst p (invariantCoeff p (Finsupp.single y (d+1)) f)
    exact hu.dvd_mul_right.mp h'

theorem to_direction {f : Poly (ZMod p)} (h : Deep p e f) (he : 239*p ≤ e) :
    DirectionalContact p f :=
  fun _ hd => directional h (by omega) hd

end Deep
end Singmaster.Contact.Direct
end
