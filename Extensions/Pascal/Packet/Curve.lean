module

public import Pascal.Packet.Axis

/-!
# Polynomial transport along a line

The elementary increment may have an arbitrary positive coordinate.
At every Taylor order the packet aperture grows by at most the order.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Graph
open Upper (axis axis_add)
open Singmaster.Products (translate)

variable {p N A : ℕ} [Fact p.Prime] {K R : Type*} [CommRing K] [CommRing R]
  [CharP K p] [CharP R p]

theorem act_map (φ : K →+* R) (g : Upper p K) (v : Ambient p N → K) :
    φ ∘ act N g v = act N (g.map φ) (φ ∘ v) := by
  funext i
  simp only [Function.comp_apply, act_apply, map_sum, _root_.map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← MvPolynomial.coeff_map, pull_map, MvPolynomial.map_monomial, _root_.map_one]

/-- Extract the coefficient of the parameter at each coordinate. -/
noncomputable def sample (n : ℕ) (v : Ambient p N → Polynomial K) : Ambient p N → K :=
  fun i => (v i).coeff n

theorem sample_act (g : Upper p K) (v : Ambient p N → Polynomial K) (n : ℕ) :
    sample n (act N (g.map Polynomial.C) v) = act N g (sample n v) := by
  funext i
  unfold sample
  rw [act_apply, ← Polynomial.lcoeff_apply, map_sum, act_apply]
  apply Finset.sum_congr rfl
  intro j _
  have he := pull_map g Polynomial.C (MvPolynomial.monomial i.val 1)
  rw [MvPolynomial.map_monomial, map_one Polynomial.C] at he
  rw [← he, MvPolynomial.coeff_map, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]

theorem sample_increment (i : Bool) (a : W p (Polynomial K))
    (ha : Ray false (early p) 1 (MvPolynomial.C a.lo)) (n : ℕ)
    {v : Ambient p N → K} (hv : v ∈ packet N A 1) :
    sample n (act N (axis i a) (Polynomial.C ∘ v)) ∈ packet N (A+n) 1 := by
  rw [packet_one_iff] at hv ⊢
  intro j hj
  unfold sample
  rw [act_apply, ← Polynomial.lcoeff_apply, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [Polynomial.lcoeff_apply, Function.comp_apply, Polynomial.coeff_mul_C]
  by_cases hk : weight (early p) k.val ≤ A
  · apply _root_.mul_eq_zero_of_left
    by_contra he
    exact hj ((axis_lower i a ha j.val k.val n he).trans (Nat.add_le_add_right hk _))
  · rw [hv k hk, mul_zero]

theorem axis_zero_base (i : Bool) (a : W p K) (ha : a.lo = 0)
    {v : Ambient p N → K} (hv : v ∈ packet N A 1) :
    act N (axis i a) v ∈ packet N A 1 := by
  have h : Ray false (early p) 1 (MvPolynomial.C (W.map Polynomial.C a).lo) := by
    rw [W.map_lo, ha, map_zero, map_zero]
    exact Ray.zero _ _ _
  have hs := sample_increment i _ h 0 hv
  rw [← Upper.map_axis, ← act_map] at hs
  have he (z : Ambient p N → K) : sample 0 (Polynomial.C ∘ z) = z := by
    funext j; simp [sample]
  rwa [he, Nat.add_zero] at hs

theorem axis_subset (N A : ℕ) (g : Upper p K) (i : Bool) {a b : W p K} (h : a.lo = b.lo) :
    packet N A (g * axis i a) ≤ packet N A (g * axis i b) := by
  intro v hv
  obtain ⟨w,rfl⟩ := mem_packet.mp hv
  have hz : (a-b).lo = 0 := by simp [sub_eq_add_neg,h]
  have hw : embed w ∈ packet N A 1 := by
    rw [packet_one]
    exact ⟨w,rfl⟩
  have ht := act_mem (g * axis i b) (axis_zero_base i (a-b) hz hw)
  rwa [mul_one, ← act_mul, mul_assoc, ← axis_add, add_sub_cancel] at ht

theorem axis_packet (N A : ℕ) (g : Upper p K) (i : Bool) {a b : W p K} (h : a.lo = b.lo) :
    packet N A (g * axis i a) = packet N A (g * axis i b) :=
  le_antisymm (axis_subset N A g i h) (axis_subset N A g i h.symm)

/-- A curve through a chosen unshifted coefficient vector. -/
noncomputable def curve (g : Upper p K) (i : Bool) (v : Ambient p N → K) :
    Ambient p N → Polynomial K :=
  act N (g.map Polynomial.C * axis i (W.teich p Polynomial.X)) (Polynomial.C ∘ v)

theorem curve_eval (g : Upper p K) (i : Bool) (v : Ambient p N → K) (t : K) :
    Polynomial.evalRingHom t ∘ curve g i v = act N (g * axis i (W.teich p t)) v := by
  have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext r
    simp
  have hc : Polynomial.evalRingHom t ∘ (Polynomial.C ∘ v) = v := by
    funext j
    simp
  have ht : W.map (Polynomial.evalRingHom t) (W.teich p Polynomial.X) = W.teich p t := by
    ext <;> simp [W.teich]
  rw [curve, act_map, Upper.map_mul, Upper.map_axis, Upper.map_map, he, hc, ht]
  rfl

theorem curve_degree (g : Upper p K) (i : Bool) (v : Ambient p N → K) (j : Ambient p N) :
    (curve g i v j).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have he : sample n (act N (axis i (W.teich p Polynomial.X)) (Polynomial.C ∘ v)) = 0 := by
    funext k
    unfold sample
    rw [act_apply, ← Polynomial.lcoeff_apply, map_sum, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro r _
    rw [Polynomial.lcoeff_apply, Function.comp_apply, Polynomial.coeff_mul_C]
    have hh := (axis_degree (p := p) (K := K) i k.val r.val).trans k.property
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hh.trans_lt hn), zero_mul]
  change sample n (curve g i v) j = _
  rw [curve, act_mul, sample_act, he, map_zero, Pi.zero_apply]

theorem curve_sample (g : Upper p K) (i : Bool) {v : Ambient p N → K}
    (hv : v ∈ packet N A 1) (x : W p K) (n : ℕ) :
    sample n (translate x.lo ∘ curve g i v) ∈ packet N (A+n) (g * axis i x) := by
  let σ := translate x.lo
  have hc : σ.comp Polynomial.C = Polynomial.C := by
    ext r
    simp [σ, Products.translate_apply]
  have hv' : σ ∘ (Polynomial.C ∘ v) = Polynomial.C ∘ v := by
    funext j
    exact DFunLike.congr_fun hc (v j)
  let d := W.map σ (W.teich p Polynomial.X) - W.map Polynomial.C x
  have hlo : d.lo = Polynomial.X := by
    simp [d, sub_eq_add_neg, W.teich, σ, Products.translate_apply]
  have hd : Ray false (early p) 1 (MvPolynomial.C d.lo) := by
    rw [hlo]
    exact Ray.parameter _ _
  have he : W.map σ (W.teich p Polynomial.X) = W.map Polynomial.C x + d :=
    (add_sub_cancel _ _).symm
  change sample n (σ ∘ curve g i v) ∈ _
  rw [curve, act_map, Upper.map_mul, Upper.map_axis, Upper.map_map, hc, hv', he,
    axis_add, ← Upper.map_axis, ← mul_assoc, ← Upper.map_mul, act_mul, sample_act]
  simpa only [mul_one] using act_mem (g * axis i x) (sample_increment i d hd n hv)

end Singmaster.Packet

