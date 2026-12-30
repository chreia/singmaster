module

public import Pascal.Packet.Bounds
public import Pascal.Packet.Indices

/-!
# Translation of coefficient functionals

The ambient space is the dual in the monomial basis. A packet is the
translate of the functionals supported at indices of small early weight.
-/

@[expose] public section

namespace Singmaster.Packet

open MvPolynomial

variable {p N A A' : ℕ} [Fact p.Prime] {K : Type*} [CommRing K]

theorem expansion {F : Poly K} (h : Bound (total p) N F) :
    F = ∑ i : Ambient p N, C (F.coeff i.val) * monomial i.val 1 := by
  apply MvPolynomial.ext
  intro j
  rw [coeff_sum]
  by_cases hj : weight (total p) j ≤ N
  · let i : Ambient p N := ⟨j,hj⟩
    rw [Finset.sum_eq_single i]
    · simp [i, C_mul_monomial, coeff_monomial]
    · intro k _ hk
      have hne : k.val ≠ j := fun he => hk (Subtype.ext he)
      simp [C_mul_monomial, coeff_monomial, hne]
    · simp
  · have hz : F.coeff j = 0 := by
      by_contra hh
      exact hj (h _ (mem_support_iff.mpr hh))
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hne : k.val ≠ j := fun he => hj (he ▸ k.property)
    simp [C_mul_monomial, coeff_monomial, hne]

/-- Pair the coefficient vector with a polynomial in the ambient variables. -/
noncomputable def pair (v : Ambient p N → K) (F : Poly K) : K :=
  ∑ j, F.coeff j.val * v j

@[simp] theorem pair_mono (v : Ambient p N → K) (i : Ambient p N) :
    pair v (monomial i.val 1) = v i := by
  simp [pair, coeff_monomial, Subtype.val_inj]

/-- Inclusion by zero off the indicated aperture. -/
noncomputable def embed : (Allowed p N A → K) →ₗ[K] (Ambient p N → K) where
  toFun v i := if h : weight (early p) i.val ≤ A then v ⟨i,h⟩ else 0
  map_add' a b := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c a := by funext i; simp only [Pi.smul_apply]; split <;> simp

omit [Fact p.Prime] in
@[simp] theorem embed_at (v : Allowed p N A → K) (i : Allowed p N A) :
    embed v i.val = v i := dite_eq_left i.property

omit [Fact p.Prime] in
theorem embed_out (v : Allowed p N A → K) (i : Ambient p N)
    (hi : ¬weight (early p) i.val ≤ A) :
    embed v i = 0 := dite_eq_right hi

omit [Fact p.Prime] in
theorem mem_embed (v : Ambient p N → K) :
    v ∈ LinearMap.range (embed (A := A)) ↔
      ∀ i, ¬weight (early p) i.val ≤ A → v i = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ i hi
    exact embed_out w i hi
  · intro h
    refine ⟨fun i => v i.val, ?_⟩
    funext i
    by_cases hi : weight (early p) i.val ≤ A
    · exact embed_at _ ⟨i,hi⟩
    · exact (embed_out _ i hi).trans (h i hi).symm

variable [CharP K p]

/-- Dual action of left multiplication on polynomial coordinates. -/
noncomputable def act (N : ℕ) (g : Upper p K) : (Ambient p N → K) →ₗ[K] (Ambient p N → K) where
  toFun v i := pair v (pull g (monomial i.val 1))
  map_add' v w := by funext i; simp [pair, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    funext i
    simp only [pair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem act_apply (g : Upper p K) (v : Ambient p N → K) (i : Ambient p N) :
    act N g v i = ∑ j, (pull g (monomial i.val 1)).coeff j.val * v j := rfl

@[simp] theorem act_one (v : Ambient p N → K) : act N 1 v = v := by
  funext i
  change pair v (pull 1 (monomial i.val 1)) = _
  rw [pull_one, pair_mono]

theorem pair_act (g : Upper p K) (v : Ambient p N → K) {F : Poly K}
    (hf : Bound (total p) N F) : pair (act N g v) F = pair v (pull g F) := by
  conv_rhs => rw [expansion hf, map_sum]
  simp only [pair, act_apply, map_mul, pull_C, coeff_sum, coeff_C_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem act_mul (g h : Upper p K) (v : Ambient p N → K) :
    act N (g*h) v = act N g (act N h v) := by
  funext i
  change pair v (pull (g*h) (monomial i.val 1)) =
    pair (act N h v) (pull g (monomial i.val 1))
  rw [pull_mul, pair_act h v ((pull_total g i.val 1).weaken i.property)]

noncomputable def action (N : ℕ) (g : Upper p K) :
    (Ambient p N → K) ≃ₗ[K] (Ambient p N → K) :=
  LinearEquiv.ofLinearMap (act N g) (act N g⁻¹)
    (LinearMap.ext fun v => by simp only [LinearMap.comp_apply, ← act_mul,
      mul_inv_cancel, act_one, LinearMap.id_apply])
    (LinearMap.ext fun v => by simp only [LinearMap.comp_apply, ← act_mul,
      inv_mul_cancel, act_one, LinearMap.id_apply])

/-- The packet at g with ambient cutoff N and aperture A. -/
noncomputable def packet (N A : ℕ) (g : Upper p K) : Submodule K (Ambient p N → K) :=
  LinearMap.range ((act N g).comp (embed (A := A)))

theorem mem_packet {g : Upper p K} {v : Ambient p N → K} :
    v ∈ packet N A g ↔ ∃ w : Allowed p N A → K, act N g (embed w) = v :=
  Iff.rfl

theorem packet_one (N A : ℕ) :
    packet N A (1 : Upper p K) = LinearMap.range (embed (p := p) (N := N) (K := K) (A := A)) := by
  ext v
  rw [mem_packet]
  simp only [act_one, LinearMap.mem_range]

theorem packet_one_iff {v : Ambient p N → K} :
    v ∈ packet N A 1 ↔ ∀ i, ¬weight (early p) i.val ≤ A → v i = 0 := by
  rw [packet_one, mem_embed]

theorem act_mem (g : Upper p K) {h : Upper p K} {v : Ambient p N → K}
    (hv : v ∈ packet N A h) : act N g v ∈ packet N A (g*h) := by
  obtain ⟨w,rfl⟩ := mem_packet.mp hv
  exact mem_packet.mpr ⟨w, act_mul g h _⟩

theorem act_mem_iff (g h : Upper p K) (v : Ambient p N → K) :
    act N g v ∈ packet N A (g*h) ↔ v ∈ packet N A h := by
  refine ⟨fun hv => ?_, act_mem g⟩
  simpa only [← act_mul, inv_mul_cancel_left, inv_mul_cancel, act_one] using act_mem g⁻¹ hv

theorem mem_iff_inv (g : Upper p K) (v : Ambient p N → K) :
    v ∈ packet N A g ↔ act N g⁻¹ v ∈ packet N A 1 := by
  simpa only [inv_mul_cancel] using (act_mem_iff (A := A) g⁻¹ g v).symm

theorem packet_mono (g : Upper p K) (h : A' ≤ A) :
    packet N A' g ≤ packet N A g := by
  intro v hv
  rw [mem_iff_inv, packet_one_iff] at hv ⊢
  exact fun i hi => hv i fun hi' => hi (hi'.trans h)

end Singmaster.Packet

