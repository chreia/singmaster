module

public import Pascal.Graph.Evaluation

/-!
# Local four-coordinate replacement

For a low second-row weight, scale the second pair by the adjoint denominator
and use the directional jet coefficients. In higher weights, the positive
degree bound forces enough powers of the second base to use Frobenius directly.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Slot MvPolynomial

variable {p m n e d : ℕ} {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]

def deficit (G U A B : W p R) : R :=
  B.lo^2 * U.lo - G.lo * (A.lo * B.lo)

noncomputable def lowLift (φ : K →+* R) (G U A B : W p R) (e : ℕ) (L : ℕ → Poly K) : R :=
  B.lo^(7164*p-2*e) * ∑ d ∈ Finset.range p,
    atRows φ G (A*B.adj) (L d) * deficit G U A B ^ d

noncomputable def highLift (φ : K →+* R) (G U A B : W p R) (q : Poly K) : R :=
  B.lo^(6782*p)*A.lo^(382*p)*atRows φ G U q

variable [Fact p.Prime] [CharP R p]

theorem map_lowLift [CharP S p] (φ : K →+* R) (ψ : R →+* S) (G U A B : W p R)
    (e : ℕ) (L : ℕ → Poly K) :
    ψ (lowLift φ G U A B e L) =
      lowLift (ψ.comp φ) (W.map ψ G) (W.map ψ U) (W.map ψ A) (W.map ψ B) e L := by
  have he : W.map ψ B.adj = (W.map ψ B).adj := by
    ext <;> simp [W.adj]
  simp only [lowLift, map_mul, map_pow, map_sum, map_atRows, he, W.map_lo, deficit, map_sub]

theorem map_highLift [CharP S p] (φ : K →+* R) (ψ : R →+* S) (G U A B : W p R)
    (q : Poly K) :
    ψ (highLift φ G U A B q) =
      highLift (ψ.comp φ) (W.map ψ G) (W.map ψ U) (W.map ψ A) (W.map ψ B) q := by
  simp only [highLift, map_mul, map_pow, map_atRows, W.map_lo]

theorem low_identity (φ : K →+* R) (G U A B : W p R) (hs : Small (B*U-G*A))
    (H : Poly K) (he : e ≤ 3582*p) (L : ℕ → Poly K)
    (hL : ∀ d < p, directional p d (component p e H) = X x^(382*p) * L d) :
    B.lo^(7164*p) * atRows φ G U (component p e H) =
      G.lo^(382*p) * lowLift φ G U A B e L := by
  let D := W.teich p (B.lo^2)*U - G*(A*B.adj)
  have hD : Small D := hs.graph
  have hbase : D.lo = deficit G U A B := by
    rw [show D.lo = (W.teich p (B.lo^2)*U).lo - (G*(A*B.adj)).lo from
      map_sub W.base (W.teich p (B.lo^2)*U) (G*(A*B.adj))]
    rfl
  have hshift : W.teich p (B.lo^2)*U = G*(A*B.adj)+D := by
    rw [show D = W.teich p (B.lo^2)*U - G*(A*B.adj) from rfl, add_sub_cancel]
  have hcomp :
      B.lo^(2*e)*atRows φ G U (component p e H) =
      G.lo^(382*p) * ∑ d ∈ Finset.range p,
        atRows φ G (A*B.adj) (L d) * deficit G U A B ^ d := by
    rw [pow_mul, ← scale_component, hshift, at_small φ G _ D hD, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hL d (Finset.mem_range.mp hd), map_mul, map_pow, hbase, mul_assoc]
    simp only [atRows, eval₂Hom_X', rows, point]
  rw [show 7164*p = 7164*p-2*e + 2*e by omega, pow_add, mul_assoc, hcomp, lowLift]
  ac_rfl

theorem high_identity (φ : K →+* R) (G U A B : W p R) (hs : Small (B*U-G*A))
    (H q : Poly K) (he : component p e H = X y^(382*p)*q) :
    B.lo^(7164*p)*atRows φ G U (component p e H) =
      G.lo^(382*p)*highLift φ G U A B q := by
  have hf := hs.frobenius
  rw [W.mul_lo, W.mul_lo] at hf
  have hf' : (B.lo*U.lo)^(382*p) = (G.lo*A.lo)^(382*p) := by
    rw [Nat.mul_comm 382 p, pow_mul, pow_mul, hf]
  rw [he, map_mul, map_pow]
  have hu : atRows φ G U (X y) = U.lo := by rw [atRows, eval₂Hom_X']; rfl
  rw [hu, highLift, show 7164*p = 6782*p + 382*p by omega, pow_add]
  calc
    _ = B.lo^(6782*p) * (B.lo*U.lo)^(382*p) * atRows φ G U q := by
      rw [mul_pow]
      ac_rfl
    _ = _ := by rw [hf', mul_pow]; ac_rfl

end Singmaster.Graph

