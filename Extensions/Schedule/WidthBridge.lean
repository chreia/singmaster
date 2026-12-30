module

public import Schedule.ExplicitSchedule
public import Assembly.Comparison

/-!
# An effective certificate for the arithmetic comparison
-/

@[expose] public section
open ArithmeticProofFramework ArithmeticProofFramework.FlatRealization

namespace Singmaster.Arithmetic.Site

theorem W_le {G τ : ℝ} (hG : 1 ≤ G) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    W G τ ≤ 6 + 2*G := by
  let pt (x z : ℝ) : EuclideanPlane := !₂[x,z]
  let f := Numerals.tour pt G τ
  have h : Flat.Vleft (y G τ) ≤ Flat.Vleft (fun i : Fin 9 => f i) := by
    apply vleftBound
    intro i
    apply subset_convexHull
    cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨7,rfl⟩
    · exact ⟨6,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨8,rfl⟩
  obtain ⟨C⟩ := Arithmetic.certificate
  have hlen := C.F.addLeRange_3 8 f
  rw [C.F.vleftIdentity] at hlen
  have h₂ : 2 * Flat.Vleft (y G τ) ≤ 2*(5+2*G) :=
    (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans
      (hlen.trans (Numerals.tour_bound pt flat rise hG ht ht'))
  unfold W
  linarith only [h₂]

end Singmaster.Arithmetic.Site

namespace Singmaster.Numerals.Setup
open Arithmetic

theorem verified_width : WidthCertificate := by
  obtain ⟨C⟩ := Arithmetic.certificate
  intro D g τ hD ht ht'
  let W := Site.W (Prices.horizontal g) τ
  have hw := Site.W_pos (Prices.horizontal g) τ
  have hg : 1 ≤ Prices.horizontal g := by
    unfold Prices.horizontal
    linarith only [Prices.factor_ge g]
  have hk : 0 ≤ Stage.charge W (Prices.xi D) :=
    Stage.charge_nonneg hw (Prices.xi_mem hD).1
  refine ⟨W,hw.le,Site.W_le hg ht.le ht',?_⟩
  intro σ j t n m n' m' h h' he d
  have : Finite (σ.Probes t m m') := d.prepared.shape.finite
  let _ : Fintype (σ.Probes t m m') := Fintype.ofFinite _
  exact d.contradiction C rfl (by
    change Stage.charge W (Prices.xi D) = _
    rw [he]) hk


/-- The same arithmetic bound works for every entry, including the two degenerate values. -/
theorem bound_all (t : ℕ) : (countedPairs t).ncard ≤ cap :=
  bounded verified_width t

end Singmaster.Numerals.Setup

#print axioms Singmaster.Numerals.Setup.exponent
#print axioms Singmaster.Numerals.Setup.cap
#print axioms Singmaster.Numerals.Setup.bound_all
