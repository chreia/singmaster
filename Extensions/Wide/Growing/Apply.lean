module

public import Wide.Polarization.Witt.Homogeneous
public import Pascal.Decoder.Order
public import Pascal.Packet.Shift

/-!
# Vanishing order and channel bounds after polarization

The weighted degree controls the domain of the translation identity.
The grading then carries each lower bound on the translated order to the
signed channel centers.
-/

@[expose] public section

namespace Singmaster.Polarization.Witt.Polarizes

open Graph MvPolynomial

theorem weight_eq_indexWeight {β : Type*} (w : β → ℕ) (e : β →₀ ℕ) :
    Finsupp.weight w e = Contact.indexWeight w e := by
  simp only [Finsupp.weight_apply, Contact.indexWeight, smul_eq_mul, Nat.mul_comm]

theorem weighted_iff_degree {β K : Type*} [CommRing K] {w : β → ℕ}
    {D : ℕ} {F : MvPolynomial β K} :
    Majority.Weighted w D F ↔ F.weightedTotalDegree w ≤ D := by
  change (∀ e ∈ F.support, Contact.indexWeight w e ≤ D) ↔ _
  simp only [← weight_eq_indexWeight, weightedTotalDegree, Finset.sup_le_iff]

variable {ι σ : Type} [Fintype ι] {D q p L : ℕ} [Fact p.Prime] {A : σ → ι → ℤ}
    {T : Scalar ι (ZMod p) →ₗ[ZMod p] Scalar σ (ZMod p)} {F : Scalar ι (ZMod p)}

theorem high (h : Polarizes A D q p T) (a : ι → W p (ZMod p))
    (hf : Majority.Weighted (weight p) D F)
    (hv : shift p a F ∈ Decoder.orderIdeal (ZMod p) (weight p) (L+1)) :
    shift p (signed A a) (T F) ∈ Decoder.orderIdeal (ZMod p) (weight p) (L+1) := by
  have hD := weighted_iff_degree.mp hf
  rw [h.translate hD a, Decoder.orderIdeal.mem]
  simp only [← weight_eq_indexWeight]
  apply h.order ((shift_total a F).trans hD)
  intro d hd
  rw [weight_eq_indexWeight]
  exact Decoder.orderIdeal.mem.mp hv d hd

theorem split (h : Polarizes A D q p T) (hf : Majority.Weighted (weight p) D F) :
    Packet.Split p (2*q*p) (T F) :=
  fun e he i => (h.channel (weighted_iff_degree.mp hf) e he i).le

end Singmaster.Polarization.Witt.Polarizes
