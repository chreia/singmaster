module

public import Pascal.Grid.Collision

/-!
# The line alternative on the translation grid

A common line meeting one mark and one target yields a bounded rational
relation between the two rows. The characteristic and all constants are explicit.
-/

@[expose] public section

namespace Singmaster.Grid

open Finset

variable {K : Type*} [CommRing K] [IsDomain K] {p : ℕ} [CharP K p]

/-- A line meeting a mark and a target, with few translates, produces the
required natural coefficient pair. No lifting of its constant is required. -/
theorem nearLine_of_field_line [DecidableEq K]
    {B M₁ M₂ n N u v i j : ℕ} {c d : K}
    (hc : c ≠ 0) (hd : d ≠ 0)
    (hM : M₁ ≤ M₂) (h₁ : 0 < M₁) (hlarge : 250000 * B ≤ M₂)
    (hp : lineThreshold B M₁ M₂ n N < p)
    (hcount : (fieldValues c d M₁ M₂).card ≤ B * M₁)
    (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hi : i ≤ M₁) (hj : j ≤ M₂) (hu : u ≤ M₁) (hv : v ≤ M₂)
    (hline : c * (n + u : ℕ) + d * (N + v : ℕ) = c * i + d * j) :
    ∃ w, NearLine (1000 * B) M₂ n N w := by
  obtain ⟨a,b,ha,hb,hab,ha',hb',hpar⟩ :=
    primitive_normal hc hd hM h₁ hlarge (max_lt_iff.mp hp).1 hcount
  refine ⟨(a.natAbs,b.natAbs), nearLine_of_grid_line ha hb hab hM hlarge ha' hb'
    hp ((card_parallel_le hc hpar _ _).trans hcount) hn hN hi hj hu hv ?_⟩
  apply mul_left_cancel₀ hc
  rw [scaled_value hpar, scaled_value hpar, hline]

/-- A line through a mark and a target cannot be a coordinate line. -/
theorem both_coeff_nonzero
    {B M₁ M₂ n N u v i j : ℕ} {c d : K}
    (hcd : c ≠ 0 ∨ d ≠ 0)
    (hB : 0 < B) (hp : lineThreshold B M₁ M₂ n N < p)
    (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hi : i < M₁) (hj : j < M₂) (hu : u ≤ M₁) (hv : v ≤ M₂)
    (hline : c * (n + u : ℕ) + d * (N + v : ℕ) = c * i + d * j) :
    c ≠ 0 ∧ d ≠ 0 := by
  have htop := (max_lt_iff.mp hp).2
  have hp₁ : n + M₁ < p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 500 * B by omega)).trans_lt
      ((Nat.le_add_right _ _).trans_lt htop)
  have hp₂ : N + M₂ < p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 500 * B by omega)).trans_lt
      ((Nat.le_add_left _ _).trans_lt htop)
  constructor
  · intro hz
    have hd := hcd.resolve_left (not_not.mpr hz)
    rw [hz, zero_mul, zero_mul, zero_add, zero_add] at hline
    have eq := small_cast_injective (by omega) (by omega) hp₂ (mul_left_cancel₀ hd hline)
    omega
  · intro hz
    have hc := hcd.resolve_right (not_not.mpr hz)
    rw [hz, zero_mul, zero_mul, add_zero, add_zero] at hline
    have eq := small_cast_injective (by omega) (by omega) hp₁ (mul_left_cancel₀ hc hline)
    omega

/-- Full finite form, with the error measured in the original lower index.
The line may have coefficients outside the prime field. -/
theorem nearLine_of_incidence [DecidableEq K]
    {B M₁ M₂ m n N u v i j : ℕ} {c d e : K}
    (hcd : c ≠ 0 ∨ d ≠ 0) (hB : 0 < B)
    (hM : M₁ ≤ M₂) (hlarge : 250000 * B ≤ M₂) (hm : M₂ ≤ 2 * m)
    (hp : lineThreshold B M₁ M₂ n N < p)
    (hcount : (fieldValues c d M₁ M₂).card ≤ B * M₁)
    (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hi : i < M₁) (hj : j < M₂) (hu : u ≤ M₁) (hv : v ≤ M₂)
    (hmark : c * i + d * j = e)
    (htarget : c * (n + u : ℕ) + d * (N + v : ℕ) = e) :
    ∃ w, NearLine (2000 * B) m n N w := by
  have hline := htarget.trans hmark.symm
  obtain ⟨hc,hd⟩ := both_coeff_nonzero hcd hB hp hn hN hi hj hu hv hline
  obtain ⟨w,hw⟩ := nearLine_of_field_line hc hd hM (by omega) hlarge hp
    hcount hn hN hi.le hj.le hu hv hline
  rw [show 2000 * B = 2 * (1000 * B) by omega]
  exact ⟨w, nearLine_shrink hm hw⟩

omit [IsDomain K] [CharP K p] in
/-- A count of labels controls the number of translates if equal labels
give the same constant on the line. -/
theorem fieldValues_card_of_labels [DecidableEq K]
    {ι : Type*} [DecidableEq ι] {M₁ M₂ : ℕ} {c d : K} (f : ℕ × ℕ → ι)
    (h : ∀ z ∈ shiftBox M₁ M₂, ∀ w ∈ shiftBox M₁ M₂, f z = f w →
      c * z.1 + d * z.2 = c * w.1 + d * w.2) :
    (fieldValues c d M₁ M₂).card ≤ ((shiftBox M₁ M₂).image f).card := by
  classical
  let g (z : ℕ × ℕ) := c * z.1 + d * z.2
  let F (a : ι) := if ha : ∃ z ∈ shiftBox M₁ M₂, f z = a then g ha.choose else 0
  apply le_trans _ (Finset.card_image_le (s := (shiftBox M₁ M₂).image f) (f := F))
  apply Finset.card_le_card
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have he : ∃ w ∈ shiftBox M₁ M₂, f w = f z := ⟨z,hz,rfl⟩
  refine mem_image.mpr ⟨f z, mem_image_of_mem f hz, ?_⟩
  dsimp only [F]
  rw [dite_eq_left he]
  exact h _ he.choose_spec.1 _ hz he.choose_spec.2

end Singmaster.Grid
