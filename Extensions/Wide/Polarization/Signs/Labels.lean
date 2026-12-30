module

public import Wide.Polarization.Signs

/-!
# Signed integer labels

A sign sum has logarithmic cost at most that of its largest input
plus the logarithm of the number of inputs. The dyadic choice gives
the required sign rows for blocks of four channels.
-/

@[expose] public section

namespace Singmaster.Polarization

variable {σ ι : Type} [Fintype ι] {A : σ → ι → ℤ}

namespace Signs

variable (h : Signs A) (b : σ) (z : ι → ℤ)
include h

omit [Fintype ι] in
theorem natAbs_entry (i : ι) : (A b i).natAbs = 1 := by
  rcases h.entry b i with e | e <;> rw [e] <;> decide

theorem natAbs_sum_le :
    (∑ i, A b i * z i).natAbs ≤ ∑ i, (z i).natAbs := by
  apply (Int.natAbs_sum_le _ _).trans
  simp only [Int.natAbs_mul,h.natAbs_entry,Nat.one_mul,le_refl]

theorem natAbs_sum {H : ℕ} (hz : ∀ i, (z i).natAbs ≤ H) :
    (∑ i, A b i * z i).natAbs ≤ Fintype.card ι * H := by
  apply (h.natAbs_sum_le b z).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hz i)

theorem natAbs_sum_power [Nonempty ι] {H S : ℕ}
    (hc : (Fintype.card ι)^(2*S) ≤ H) (hz : ∀ i, ((z i).natAbs+1)^(2*S) ≤ H) :
    ((∑ i, A b i * z i).natAbs+1)^S ≤ H := by
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => (z i).natAbs) Finset.univ_nonempty
  have hle := h.natAbs_sum b z (fun i => hmax i (Finset.mem_univ _))
  have hp : (∑ i, A b i * z i).natAbs+1 ≤ Fintype.card ι * ((z j).natAbs+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add hle Fintype.card_pos
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← Nat.pow_mul,Nat.mul_comm S]
  apply (Nat.pow_le_pow_left hp _).trans
  rw [Nat.mul_pow,Nat.pow_two]
  exact Nat.mul_le_mul hc (hz j)

end Signs

/-- An exact dyadic block schedule for a prescribed input type. -/
theorem dyadic_signs {n : ℕ} (h : Fintype.card ι ≤ 2*n+2) :
    ∃ A : (Fin (4^n) × Fin 4) → ι → ℤ, Signs A ∧ Linear.Moments A := by
  apply exists_moments
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    show 4^n*4 = 2^(2*n+2) by rw [Nat.pow_add,Nat.pow_mul]]
  exact Nat.pow_dvd_pow _ h

theorem input_signs {n a : ℕ} (h : a+3 ≤ 2*n) :
    ∃ A : (Fin (4^n) × Fin 4) → (Fin (a+1) ⊕ Fin 4) → ℤ,
      Signs A ∧ Linear.Moments A := by
  apply dyadic_signs
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

end Singmaster.Polarization

