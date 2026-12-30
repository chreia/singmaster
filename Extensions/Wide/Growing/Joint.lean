module

public import Pascal.Packet.Decode
public import Wide.Polarization.Witt.Homogeneous
public import Pascal.Decoder.Order

/-!
# Packet decoding after a joint translation

All channel tests are translated, including those without a packet hypothesis.
A separate degree bound limits the contribution of each exceptional channel
to the total order.
-/

@[expose] public section

namespace Singmaster.Packet

open MvPolynomial Singmaster.Graph Singmaster.Polarization

theorem orderIdeal_iff_weight {σ K : Type*} [CommRing K] {w : σ → ℕ} {L : ℕ}
    {F : MvPolynomial σ K} :
    F ∈ Decoder.orderIdeal K w (L + 1) ↔ ∀ e ∈ F.support, L < Finsupp.weight w e := by
  have same (e : σ →₀ ℕ) : Contact.indexWeight w e = Finsupp.weight w e := by
    simp only [Contact.indexWeight, Finsupp.weight_apply, smul_eq_mul, mul_comm]
  simp only [Decoder.orderIdeal.mem, same, Nat.succ_le_iff]

variable {I K : Type} [Fintype I] [Field K] {p A D N k L : ℕ}

theorem weight_eq_sum_sector (p : ℕ) (e : I × Bool →₀ ℕ) :
    Finsupp.weight (Witt.weight p) e = ∑ i, Witt.sector p e i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [Witt.weight, Witt.sector, add_comm, mul_comm]

/-- Every high-weight term has a good channel exceeding its aperture. -/
theorem high_of_joint_weight (bad : Finset I) {F : Channels I K}
    (hf : Split p D F) (hb : bad.card ≤ k) (hL : Fintype.card I * A + k * D ≤ L)
    (ho : ∀ e ∈ F.support, L < Finsupp.weight (Witt.weight p) e) :
    High p A (fun i => i ∈ bad) F := by
  classical
  intro e he
  by_contra h
  have horder := ho e he
  rw [weight_eq_sum_sector] at horder
  apply horder.not_ge
  calc
    ∑ i, Witt.sector p e i ≤ ∑ i, (A + if i ∈ bad then D else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ bad
      · rw [ite_eq_left hi]
        exact (hf e he i).trans (Nat.le_add_left _ _)
      · rw [ite_eq_right hi, add_zero]
        exact le_of_not_gt fun hgt => h ⟨i, hi, hgt⟩
    _ = Fintype.card I * A + bad.card * D := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem Finset.univ bad (fun _ => D)]
      simp
    _ ≤ _ := (Nat.add_le_add_left (Nat.mul_le_mul_right D hb) _).trans hL

variable [Fact p.Prime] [CharP K p]

omit [Fintype I] in
theorem shift_all (a : I → W p K) :
    shift a (fun _ => False) = Witt.shift p a := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [Witt.shift]
  · rintro ⟨i, b⟩
    cases b <;> simp [shift_base, shift_top, Witt.shift, Witt.pick, Witt.coordinate, W.add_hi]

omit [Fintype I] in
theorem Split.full_shift {V : Channels I K} (hf : Split p D V) (a : I → W p K) :
    Split p D (Witt.shift p a V) := by
  intro e he i
  obtain ⟨d, hd, hle⟩ := Witt.shift_sector a he i
  exact hle.trans (hf d hd i)

/-- Translate every test before using packet membership in the good channels. -/
theorem decode_zero_weight (ν : I → Upper p K) (u : I → Small p A)
    (v : I → Ambient p N → K) (a : I → W p K) (bad : Finset I) {V : Channels I K}
    (hD : A + D ≤ N) (hf : Split p D V) (hb : bad.card ≤ k)
    (hL : Fintype.card I * A + k * D ≤ L)
    (ho : ∀ e ∈ (Witt.shift p a V).support, L < Finsupp.weight (Witt.weight p) e)
    (hv : ∀ i, i ∉ bad → v i ∈ packet N A (Upper.center (a i) * ν i)) :
    decode ν u v V = 0 := by
  let M : I → Poly K := fun i => monomial (u i).val 1
  let g := fun i => Upper.center (a i) * ν i
  let U := fun i => test (ν i) (M i) (v i)
  let R := fun i => test 1 (pull (g i) (M i)) (act N (g i)⁻¹ (v i))
  have ht : scalar U V = scalar R (shift a (fun _ => False) V) := by
    refine scalar_shift a U R ?_ hf
    intro i e he
    exact test_translate (ν i) (a i) (u i) (v i) e hD he
  change scalar U V = _
  rw [ht, shift_all]
  apply scalar_high R _ (high_of_joint_weight bad (hf.full_shift a) hb hL ho)
  intro i hi e he
  exact test_high _ ((mem_iff_inv _ _).mp (hv i hi)) e he

/-- A single order bound for the whole translate suffices for vanishing. -/
theorem decode_zero_joint (ν : I → Upper p K) (u : I → Small p A)
    (v : I → Ambient p N → K) (a : I → W p K) (bad : Finset I) {V : Channels I K}
    (hD : A + D ≤ N) (hf : Split p D V) (hb : bad.card ≤ k)
    (hL : Fintype.card I * A + k * D ≤ L)
    (ho : Witt.shift p a V ∈ Decoder.orderIdeal K (Witt.weight p) (L + 1))
    (hv : ∀ i, i ∉ bad → v i ∈ packet N A (Upper.center (a i) * ν i)) :
    decode ν u v V = 0 :=
  decode_zero_weight ν u v a bad hD hf hb hL (orderIdeal_iff_weight.mp ho) hv

end Singmaster.Packet
