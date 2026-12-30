module

public import Pascal.Products.HelperEstimates

/-!
# Dimension bounds for the ordinary matrices

A box of side floor(J/4)+1 fits inside the total-degree jet set. The
weighted rows fit a box whose four side lengths are proportional to
M, N, e and e respectively.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {x y a b c d M N e J W L u C D : ℕ}

theorem card_box {r : Exp4 → Prop}
    (hr : ∀ s, r s → s 0 < a ∧ s 1 < b ∧ s 2 < c ∧ s 3 < d) :
    Nat.card (Subtype r) ≤ a*b*c*d := by
  let f : Subtype r → Fin a × Fin b × Fin c × Fin d := fun s =>
    (⟨s.1 0, (hr _ s.2).1⟩, ⟨s.1 1, (hr _ s.2).2.1⟩, ⟨s.1 2, (hr _ s.2).2.2.1⟩,
      ⟨s.1 3, (hr _ s.2).2.2.2⟩)
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    ext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl | rfl
    · exact congrArg (fun z => z.1.val) h
    · exact congrArg (fun z => z.2.1.val) h
    · exact congrArg (fun z => z.2.2.1.val) h
    · exact congrArg (fun z => z.2.2.2.val) h
  simpa only [Nat.card_prod, Nat.card_fin, Nat.mul_assoc] using Nat.card_le_card_of_injective f hf

theorem jet_card_upper (J : ℕ) : Nat.card (Jet J) ≤ (J+1)^4 := by
  rw [show (J+1)^4 = (J+1)*(J+1)*(J+1)*(J+1) by ring]
  apply card_box
  intro s hs
  change s.degree ≤ J at hs
  rw [degree_four] at hs
  omega

/-- All orders in the four-dimensional box of side a+1 occur as ordinary jets. -/
noncomputable def jetBox (h : 4*a ≤ J) (f : Fin 4 → Fin (a+1)) : Jet J :=
  ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val), by
    rw [degree_four]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    omega⟩

theorem jetBox_injective (h : 4*a ≤ J) : Function.Injective (jetBox h) := by
  intro f g he
  funext j
  apply Fin.ext
  have hh := congrArg (fun r : Jet J => r.1 j) he
  simpa only [jetBox, Finsupp.equivFunOnFinite_symm_apply_apply] using hh

theorem jet_card_lower (h : 4*a ≤ J) : (a+1)^4 ≤ Nat.card (Jet J) := by
  simpa only [Nat.card_fun, Nat.card_fin] using
    Nat.card_le_card_of_injective _ (jetBox_injective h)

theorem jet_card_ratio (J : ℕ) : (J+1)^4 ≤ 256 * Nat.card (Jet J) := by
  have h : J+1 ≤ 4 * (J/4+1) := Nat.lt_mul_div_succ _ (by decide : 0 < 4)
  have h' := Nat.pow_le_pow_left h 4
  rw [Nat.mul_pow] at h'
  exact h'.trans (Nat.mul_le_mul_left _ (jet_card_lower (Nat.mul_div_le J 4)))

theorem row_card_upper (x y J : ℕ) :
    Nat.card (Subtype (Row x y J)) ≤ x*y*(J+1)^4 := by
  rw [show x*y*(J+1)^4 = (x*(J+1))*(y*(J+1))*(J+1)*(J+1) by ring]
  apply card_box
  intro s hs
  exact ⟨hs.1, hs.2.1, by have := hs.2.2; omega, by have := hs.2.2; omega⟩

theorem row_card_ratio (x y J : ℕ) :
    Nat.card (Subtype (Row x y J)) ≤ 256 * Nat.card ((Fin x × Fin y) × Jet J) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  apply (row_card_upper _ _ _).trans
  rw [Nat.mul_left_comm 256]
  exact Nat.mul_le_mul_left _ (jet_card_ratio J)

/-- Explicit degree bounds for each of the four ordinary coordinates. -/
theorem weighted_degrees (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    {s : Exp4} (hs : WeightedRow (weights4 M N e) (W * scale4 M N e) s) :
    s 0 ≤ M*W ∧ s 1 ≤ N*W ∧ s 2 ≤ e*W ∧ s 3 ≤ e*W := by
  rw [weightedRow_iff] at hs
  change N*e*s 0 + M*e*s 1 + M*N*s 2 + M*N*s 3 ≤ W*(M*N*e) at hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hN he)
    exact le_trans (show N*e*s 0 ≤ W*(M*N*e) by omega) (le_of_eq (by ac_rfl))
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hM he)
    exact le_trans (show M*e*s 1 ≤ W*(M*N*e) by omega) (le_of_eq (by ac_rfl))
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hM hN)
    exact le_trans (show M*N*s 2 ≤ W*(M*N*e) by omega) (le_of_eq (by ac_rfl))
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hM hN)
    exact le_trans (show M*N*s 3 ≤ W*(M*N*e) by omega) (le_of_eq (by ac_rfl))

theorem weighted_card_upper (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    (hd : d ≤ W * scale4 M N e) :
    Nat.card (Subtype (WeightedRow (weights4 M N e) d)) ≤ M*N*e^2*(W+1)^4 := by
  have hh : M*N*e^2*(W+1)^4 = M*(W+1)*(N*(W+1))*(e*(W+1))*(e*(W+1)) := by ring
  rw [hh]
  apply card_box
  intro s hs
  obtain ⟨h₀, h₁, h₂, h₃⟩ := weighted_degrees hM hN he (hs.mono hd)
  simp only [Nat.mul_add, Nat.mul_one]
  omega

theorem probe_finite (hM : 0 < M) (hN : 0 < N) (he : 0 < e) :
    Finite (Probe M N e L u C D) := by
  have hθ := weights4_pos hM hN he
  let _ : Fintype (Subtype (firstRows M N e L u D)) :=
    (weightedRows_finite hθ _).fintype
  let _ : Fintype (Subtype (secondRows M N e L u C)) :=
    (weightedRows_finite hθ _).fintype
  exact Finite.of_fintype _

theorem probe_card_upper (hM : 0 < M) (hN : 0 < N) (he : 0 < e) :
    Nat.card (Probe M N e L u C D) ≤ 2 * (M*N*e^2*((D+C+2)*(L*u)+1)^4) := by
  have hθ := weights4_pos hM hN he
  have h₁ : Finite (Subtype (firstRows M N e L u D)) :=
    (weightedRows_finite hθ _).to_subtype
  have h₂ : Finite (Subtype (secondRows M N e L u C)) :=
    (weightedRows_finite hθ _).to_subtype
  rw [Probe, Nat.card_sum, two_mul]
  apply Nat.add_le_add
  · apply weighted_card_upper hM hN he
    exact (firstCut_upper _ _ _ _).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega)))
  · apply weighted_card_upper hM hN he
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- A uniform ratio once the two lengths and the row cutoff are compared
with the corresponding numbers of interpolation nodes and orders. -/
theorem probe_card_ratio {R K : ℕ} (hM : 0 < M) (hN : 0 < N) (he : 0 < e)
    (hx : M ≤ R*x) (hy : N ≤ R*y) (hK : (D+C+2)*(L*u)+1 ≤ K*(J+1)) :
    Nat.card (Probe M N e L u C D) ≤
      512 * R^2 * e^2 * K^4 * Nat.card ((Fin x × Fin y) × Jet J) := by
  have h₁ := Nat.mul_le_mul hx hy
  have h₂ := Nat.pow_le_pow_left hK 4
  rw [Nat.mul_pow] at h₂
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ (jet_card_ratio J))
  apply (probe_card_upper hM hN he).trans
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_right (e^2) h₁) h₃)).trans
  exact le_of_eq (by ring)

/-- Taking the excess length floor(m/r) supplies the required comparison. -/
theorem window_card_le (m : ℕ) {r : ℕ} (hr : 0 < r) :
    m + m/r ≤ (r+1)*(m/r+1) := by
  have := Nat.lt_mul_div_succ m hr
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem repeated_cut_le {P : ℕ} (hL : 0 < L) (hu : 0 < u) (hu' : u ≤ P*(J+1)) :
    (D+C+2)*(L*u)+1 ≤ ((D+C+3)*L*P)*(J+1) := by
  have h₀ := Nat.mul_pos hL hu
  have h₁ := Nat.mul_le_mul_left ((D+C+3)*L) hu'
  linarith only [h₀, h₁]

/-- For fixed r, P, e, C and D the row-to-column ratio grows at most
as the fourth power of the number of repetitions L. -/
theorem repeated_probe_ratio {m n r P : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (he : 0 < e) (hL : 0 < L) (hu : 0 < u) (hu' : u ≤ P*(J+1)) :
    Nat.card (Probe (m+m/r) (n+n/r) e L u C D) ≤
      512 * (r+1)^2 * e^2 * ((D+C+3)*L*P)^4 *
        Nat.card ((Fin (m/r+1) × Fin (n/r+1)) × Jet J) :=
  probe_card_ratio (Nat.add_pos_left hm _) (Nat.add_pos_left hn _) he
    (window_card_le m hr) (window_card_le n hr)
    (repeated_cut_le hL hu hu')

end Singmaster.Products
