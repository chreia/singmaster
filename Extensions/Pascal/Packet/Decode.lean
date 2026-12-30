module

public import Pascal.Packet.Central

/-!
# The packet decoder

One matrix suffices for every choice of channel centers. In each good
channel a packet tests only the central coefficients below its aperture.
The other channels may carry arbitrary vectors.
-/

@[expose] public section

namespace Singmaster.Packet

open MvPolynomial Singmaster.Graph

variable {I K : Type*} [Fintype I] [Field K]
  {p A D N : ℕ} [Fact p.Prime] [CharP K p]

/-- Apply the independent central tests, one for each channel. -/
noncomputable def decode (ν : I → Upper p K) (r : I → Small p A) (v : I → Ambient p N → K) :
    Channels I K →ₗ[K] K :=
  scalar (fun i => test (ν i) (monomial (r i).val 1) (v i))

theorem decode_one (ν : I → Upper p K) (r : I → Small p A) (v : I → Ambient p N → K)
    (h : A ≤ N) : decode ν r v 1 = ∏ i, project h (v i) (r i) := by
  unfold decode
  rw [← map_one C, scalar_C, one_mul]
  exact Finset.prod_congr rfl fun i _ => test_one _ _ _ h

theorem decode_zero (ν : I → Upper p K) (r : I → Small p A) (v : I → Ambient p N → K)
    (y : I → W p K) {bad : I → Prop} [DecidablePred bad] {F : Channels I K}
    (hD : A+D ≤ N) (hf : Split p D F) (ho : High p A bad (shift y bad F))
    (hv : ∀ i, ¬bad i → v i ∈ packet N A (Upper.center (y i) * ν i)) :
    decode ν r v F = 0 := by
  let M : I → Poly K := fun i => monomial (r i).val 1
  let g := fun i => Upper.center (y i) * ν i
  let L := fun i => test (ν i) (M i) (v i)
  let R := fun i => if bad i then L i else
    test 1 (pull (g i) (M i)) (act N (g i)⁻¹ (v i))
  have hr : ∀ i, ∀ e : Bool →₀ ℕ, e false + p*e true ≤ D →
      L i (monomial e 1) = R i (if bad i then monomial e 1 else shiftOne (y i) (monomial e 1)) := by
    intro i e he
    by_cases hi : bad i
    · simp [R, hi]
    · simp only [R,ite_eq_right hi]
      exact test_translate (ν i) (y i) (r i) (v i) e hD he
  change scalar L F = _
  rw [scalar_shift y L R hr hf]
  apply scalar_high R _ ho
  intro i hi e he
  simp only [R,ite_eq_right hi]
  exact test_high _ ((mem_iff_inv _ _).mp (hv i hi)) e he

/-- Matrix form of the decoder on decomposable input vectors. -/
theorem decode_matrix [DecidableEq I] (ν : I → Upper p K) (r : I → Small p A)
    (v : I → Ambient p N → K) (F : Channels I K) :
    decode ν r v F = ∑ j : I → Ambient p N,
      decode ν r (fun i => Pi.single (j i) (1 : K)) F * ∏ i, v i (j i) := by
  unfold decode
  simp only [scalar_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  let f (i : I) (j : Ambient p N) :=
    test (ν i) (monomial (r i).val 1) (Pi.single j 1) (monomial (e.curry i) 1) * v i j
  have he (i : I) : test (ν i) (monomial (r i).val 1) (v i) (monomial (e.curry i) 1) =
      ∑ j, f i j := test_matrix _ _ _ _
  simp only [he, Fintype.prod_sum, Finset.mul_sum, f, Finset.prod_mul_distrib, mul_assoc]

end Singmaster.Packet

