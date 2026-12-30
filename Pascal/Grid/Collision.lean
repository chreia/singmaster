module

public import Pascal.Grid.LineLift

/-!
# A repeated translate gives a primitive normal

The argument uses the cardinality of a rectangular set of integer shifts,
so it also applies to lines over an algebraic closure of the residue field.
-/

@[expose] public section

namespace Singmaster.Grid

open Finset

/-- This works for any labels, including associate classes of factors. -/
theorem shift_collision {ι : Type*} [DecidableEq ι] {B M₁ M₂ : ℕ}
    (hlarge : 250000 * B ≤ M₂) (f : ℕ × ℕ → ι)
    (hcount : ((shiftBox M₁ M₂).image f).card ≤ B * M₁) :
    ∃ z ∈ shiftBox M₁ M₂, ∃ w ∈ shiftBox M₁ M₂, z ≠ w ∧ f z = f w := by
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (hcount.trans_lt (shiftBox_card_gt hlarge)) (fun _ hz => mem_image_of_mem f hz)

/-- Divide a nonzero perpendicular vector by the gcd of its coordinates. -/
theorem primitive_perpendicular {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ Nat.Coprime a.natAbs b.natAbs ∧
      a.natAbs ≤ y.natAbs ∧ b.natAbs ≤ x.natAbs ∧ a * x + b * y = 0 := by
  let d := y.natAbs.gcd x.natAbs
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hy)
  have hdn : (d : ℤ) ≠ 0 := by omega
  have hdx : (d : ℤ) ∣ x := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hdy : (d : ℤ) ∣ y := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hx' : x / d ≠ 0 := by
    intro h
    apply hx
    rw [← Int.ediv_mul_cancel hdx, h, zero_mul]
  have hy' : y / d ≠ 0 := by
    intro h
    apply hy
    rw [← Int.ediv_mul_cancel hdy, h, zero_mul]
  refine ⟨y / d, -(x / d), hy', neg_ne_zero.mpr hx', ?_,
    Int.natAbs_ediv_le_natAbs _ _, ?_, ?_⟩
  · rw [Int.natAbs_neg, Int.natAbs_ediv_of_dvd hdy, Int.natAbs_ediv_of_dvd hdx,
      Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hd
  · rw [Int.natAbs_neg]
    exact Int.natAbs_ediv_le_natAbs _ _
  · apply mul_right_cancel₀ hdn
    calc
      _ = y / d * d * x - x / d * d * y := by ring
      _ = _ := by rw [Int.ediv_mul_cancel hdy, Int.ediv_mul_cancel hdx]; ring

variable {K : Type*} [CommRing K] [IsDomain K] {p : ℕ} [CharP K p]

omit [IsDomain K] in
/-- A collision in one coordinate would be a genuine equality of integers. -/
theorem small_cast_injective {x y M : ℕ} (hx : x ≤ M) (hy : y ≤ M)
    (hp : M < p) (h : (x : K) = (y : K)) : x = y := by
  have hc : (((x : ℤ) - y : ℤ) : K) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero.mpr h]
  have h₀ := eq_zero_of_dvd_of_natAbs_lt ((CharP.intCast_eq_zero_iff K p _).mp hc)
    (by omega)
  omega

theorem normal_of_collision {M₁ M₂ : ℕ} {c d : K}
    (hc : c ≠ 0) (hd : d ≠ 0) (hp₁ : M₁ < p) (hp₂ : M₂ < p)
    {z w : ℕ × ℕ} (hz : z ∈ shiftBox M₁ M₂) (hw : w ∈ shiftBox M₁ M₂)
    (hne : z ≠ w) (he : c * z.1 + d * z.2 = c * w.1 + d * w.2) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ Nat.Coprime a.natAbs b.natAbs ∧
      a.natAbs ≤ M₂ ∧ b.natAbs ≤ M₁ ∧ c * (b : K) = d * (a : K) := by
  obtain ⟨hz₁,hz₂⟩ := mem_shiftBox.mp hz
  obtain ⟨hw₁,hw₂⟩ := mem_shiftBox.mp hw
  have hx : (z.1 : K) ≠ w.1 := by
    intro he₁
    rw [he₁] at he
    have he₂ := mul_left_cancel₀ hd (add_left_cancel he)
    exact hne (Prod.ext (small_cast_injective (by omega) (by omega) hp₁ he₁)
      (small_cast_injective (by omega) (by omega) hp₂ he₂))
  have hy : (z.2 : K) ≠ w.2 := by
    intro he₂
    rw [he₂] at he
    exact hx (mul_left_cancel₀ hc (add_right_cancel he))
  have hx' : (z.1 : ℤ) - w.1 ≠ 0 := by
    intro heq
    apply hx
    have hz₁' : z.1 = w.1 := by omega
    rw [hz₁']
  have hy' : (z.2 : ℤ) - w.2 ≠ 0 := by
    intro heq
    apply hy
    have hz₂' : z.2 = w.2 := by omega
    rw [hz₂']
  obtain ⟨a,b,ha,hb,hab,ha',hb',hperp⟩ := primitive_perpendicular hx' hy'
  refine ⟨a,b,ha,hb,hab,ha'.trans (by omega),hb'.trans (by omega),?_⟩
  have hcast := congrArg (fun t : ℤ => (t : K)) hperp
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    Int.cast_zero] at hcast
  have hh : c * ((z.1 : K) - w.1) + d * ((z.2 : K) - w.2) = 0 := by
    rw [mul_sub, mul_sub, sub_add_sub_comm, he, sub_self]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  apply sub_eq_zero.mp
  calc
    _ = (b : K) * (c * ((z.1 : K) - w.1) + d * ((z.2 : K) - w.2)) -
      d * ((a : K) * ((z.1 : K) - w.1) + (b : K) * ((z.2 : K) - w.2)) := by ring
    _ = 0 := by rw [hh, hcast, mul_zero, mul_zero, sub_self]

omit [CharP K p] [IsDomain K] in
theorem scaled_value {a b c d : K} (h : c * b = d * a) (x y : K) :
    c * (a * x + b * y) = a * (c * x + d * y) := by
  calc
    _ = a * (c * x) + c * b * y := by ring
    _ = _ := by rw [h]; ring

omit [CharP K p] in
theorem card_parallel_le [DecidableEq K] {a b c d : K}
    (hc : c ≠ 0) (h : c * b = d * a) (M₁ M₂ : ℕ) :
    (fieldValues a b M₁ M₂).card ≤ (fieldValues c d M₁ M₂).card := by
  let f (x : K) := a * x
  apply le_trans _ (Finset.card_image_le (s := fieldValues c d M₁ M₂) (f := f))
  apply Finset.card_le_card_of_injOn (fun x => c * x)
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_coe.mp hx)
    exact mem_image.mpr ⟨_, mem_image_of_mem _ hz, (scaled_value h _ _).symm⟩
  · intro x _ y _ heq
    exact mul_left_cancel₀ hc heq

/-- A line over any field of characteristic p with few translates has a
primitive integer normal of bounded height. -/
theorem primitive_normal [DecidableEq K] {B M₁ M₂ : ℕ} {c d : K}
    (hc : c ≠ 0) (hd : d ≠ 0) (hM : M₁ ≤ M₂) (h₁ : 0 < M₁)
    (hlarge : 250000 * B ≤ M₂) (hp : 4 * M₁ * M₂ < p)
    (hcount : (fieldValues c d M₁ M₂).card ≤ B * M₁) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ Nat.Coprime a.natAbs b.natAbs ∧
      a.natAbs ≤ M₂ ∧ b.natAbs ≤ M₁ ∧ c * (b : K) = d * (a : K) := by
  have hp₂ : M₂ < p := (Nat.le_mul_of_pos_left M₂ (show 0 < 4 * M₁ by omega)).trans_lt hp
  obtain ⟨z,hz,w,hw,hne,he⟩ := shift_collision hlarge
    (fun z => c * z.1 + d * z.2) hcount
  exact normal_of_collision hc hd (hM.trans_lt hp₂) hp₂ hz hw hne he

end Singmaster.Grid
