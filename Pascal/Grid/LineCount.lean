module

public import Pascal.Inputs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Counting translates of a primitive integer line

A rectangle of shifts produces many different constants in the equation of
the line. Restricting one coordinate to a complete set of distinct residues
makes the shift map injective on a smaller rectangle.
-/

@[expose] public section

namespace Singmaster.Grid

open Finset

/-- The integer shifts through one fiftieth of each side. -/
def shiftBox (M₁ M₂ : ℕ) : Finset (ℕ × ℕ) :=
  range (M₁ / 500 + 1) ×ˢ range (M₂ / 500 + 1)

@[simp] theorem mem_shiftBox {M₁ M₂ : ℕ} {z : ℕ × ℕ} :
    z ∈ shiftBox M₁ M₂ ↔ z.1 ≤ M₁ / 500 ∧ z.2 ≤ M₂ / 500 := by
  simp only [shiftBox, mem_product, mem_range, Nat.lt_succ_iff]

/-- Change in the constant of an integer line under a translation. -/
def lineValue (a b : ℤ) (z : ℕ × ℕ) : ℤ := a * z.1 + b * z.2

def lineValues (a b : ℤ) (M₁ M₂ : ℕ) : Finset ℤ :=
  (shiftBox M₁ M₂).image (lineValue a b)

/-- The same change in the residue field. -/
def residueValues (p : ℕ) (a b : ℤ) (M₁ M₂ : ℕ) : Finset (ZMod p) :=
  (shiftBox M₁ M₂).image fun z => (a : ZMod p) * z.1 + (b : ZMod p) * z.2

theorem eq_zero_of_dvd_of_natAbs_lt {x : ℤ} {m : ℕ}
    (hd : (m : ℤ) ∣ x) (hs : x.natAbs < m) : x = 0 := by
  by_contra h
  exact (Nat.not_le.mpr hs) (Nat.le_of_dvd (Int.natAbs_pos.mpr h)
    (Int.ofNat_dvd_left.mp hd))

private theorem coordinate_unique {a b : ℤ} (hb : b ≠ 0)
    (hc : Nat.Coprime a.natAbs b.natAbs) {x y u v : ℕ}
    (hx : x < b.natAbs) (hu : u < b.natAbs)
    (he : a * x + b * y = a * u + b * v) : x = u ∧ y = v := by
  have hr : a * ((x : ℤ) - u) = b * ((v : ℤ) - y) := by
    rw [mul_sub, mul_sub]
    omega
  have hd : b ∣ a * ((x : ℤ) - u) := ⟨_, hr⟩
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul] at hd'
  have hsmall : ((x : ℤ) - u).natAbs < b.natAbs := by omega
  have heq := eq_zero_of_dvd_of_natAbs_lt
    (Int.ofNat_dvd_left.mpr (hc.symm.dvd_of_dvd_mul_left hd')) hsmall
  have hxu : x = u := by omega
  subst u
  have hyv : (y : ℤ) = v := mul_left_cancel₀ hb (add_left_cancel he)
  exact ⟨rfl, by omega⟩

theorem lower_bound_second {a b : ℤ} (hb : b ≠ 0)
    (hc : Nat.Coprime a.natAbs b.natAbs) (M₁ M₂ : ℕ) :
    min (M₁ / 500 + 1) b.natAbs * (M₂ / 500 + 1) ≤ (lineValues a b M₁ M₂).card := by
  let S := range (min (M₁ / 500 + 1) b.natAbs) ×ˢ range (M₂ / 500 + 1)
  have h : S.card ≤ (lineValues a b M₁ M₂).card := by
    apply Finset.card_le_card_of_injOn (lineValue a b)
    · intro z hz
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_coe.mp hz)
      exact mem_image.mpr ⟨z, mem_shiftBox.mpr
        ⟨Nat.le_of_lt_succ ((mem_range.mp hx).trans_le (min_le_left _ _)),
          Nat.le_of_lt_succ (mem_range.mp hy)⟩, rfl⟩
    · intro z hz w hw he
      have h₁ := (mem_range.mp (mem_product.mp (mem_coe.mp hz)).1).trans_le
        (min_le_right _ _)
      have h₂ := (mem_range.mp (mem_product.mp (mem_coe.mp hw)).1).trans_le
        (min_le_right _ _)
      obtain ⟨hx, hy⟩ := coordinate_unique hb hc h₁ h₂ (y := z.2) (v := w.2) he
      exact Prod.ext hx hy
  simpa only [S, card_product, card_range] using h

theorem lineValues_swap (a b : ℤ) (M₁ M₂ : ℕ) :
    lineValues b a M₂ M₁ = lineValues a b M₁ M₂ := by
  ext v
  simp only [lineValues, mem_image, mem_shiftBox, lineValue]
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
    exact ⟨(y,x), ⟨hy,hx⟩, add_comm _ _⟩
  · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
    exact ⟨(y,x), ⟨hy,hx⟩, add_comm _ _⟩

theorem lower_bound_first {a b : ℤ} (ha : a ≠ 0)
    (hc : Nat.Coprime a.natAbs b.natAbs) (M₁ M₂ : ℕ) :
    min (M₂ / 500 + 1) a.natAbs * (M₁ / 500 + 1) ≤ (lineValues a b M₁ M₂).card := by
  rw [← lineValues_swap]
  exact lower_bound_second ha hc.symm M₂ M₁

theorem shiftBox_card_gt {B M₁ M₂ : ℕ} (hlarge : 250000 * B ≤ M₂) :
    B * M₁ < (shiftBox M₁ M₂).card := by
  rw [shiftBox, card_product, card_range, card_range]
  calc
    _ ≤ B * (500 * (M₁ / 500 + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = (M₁ / 500 + 1) * (500 * B) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

private theorem bound_min {A B M U V : ℕ} (hv : M ≤ V)
    (hsize : B * M < (U / 500 + 1) * (V / 500 + 1))
    (hle : min (U / 500 + 1) A * (V / 500 + 1) ≤ B * M) : A ≤ 500 * B := by
  have hlt : A < U / 500 + 1 := by
    by_contra! h
    rw [min_eq_left h] at hle
    exact hsize.not_ge hle
  rw [min_eq_right hlt.le] at hle
  have h₁ : B * M ≤ 500 * B * (V / 500 + 1) := by
    calc
      _ ≤ B * (500 * (V / 500 + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right (hle.trans h₁) (by omega)

/-- A bound on the longer side suffices, even for a fixed shorter side.
Saturation in either coordinate would count the entire shift box. -/
theorem coeff_bound {a b : ℤ} {B M₁ M₂ : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : Nat.Coprime a.natAbs b.natAbs) (hM : M₁ ≤ M₂) (hlarge : 250000 * B ≤ M₂)
    (hcount : (lineValues a b M₁ M₂).card ≤ B * M₁) :
    a.natAbs ≤ 500 * B ∧ b.natAbs ≤ 500 * B := by
  have hsize := shiftBox_card_gt (M₁ := M₁) hlarge
  rw [shiftBox, card_product, card_range, card_range] at hsize
  exact ⟨bound_min le_rfl (by rw [Nat.mul_comm (M₂ / 500 + 1)]; exact hsize)
    ((lower_bound_first ha hc M₁ M₂).trans hcount),
    bound_min hM hsize ((lower_bound_second hb hc M₁ M₂).trans hcount)⟩

theorem eq_of_cast_eq_of_natAbs_lt {x y : ℤ} {p : ℕ}
    (he : (x : ZMod p) = (y : ZMod p)) (hs : (y - x).natAbs < p) : x = y := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp he
  have heq := eq_zero_of_dvd_of_natAbs_lt hd hs
  omega

theorem abs_lineValue_le {a b : ℤ} {M₁ M₂ : ℕ} (ha : a.natAbs ≤ M₂)
    (hb : b.natAbs ≤ M₁) {z : ℕ × ℕ} (hz : z ∈ shiftBox M₁ M₂) :
    (lineValue a b z).natAbs ≤ 2 * M₁ * M₂ := by
  obtain ⟨hx, hy⟩ := mem_shiftBox.mp hz
  apply (Int.natAbs_add_le _ _).trans
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  calc
    _ ≤ M₂ * M₁ + M₁ * M₂ := Nat.add_le_add
      (Nat.mul_le_mul ha (by omega)) (Nat.mul_le_mul hb (by omega))
    _ = _ := by ring

/-- Reduction preserves the cardinality of the translated constants if the
modulus exceeds the maximum possible difference. No primality is needed. -/
theorem card_residueValues {a b : ℤ} {M₁ M₂ p : ℕ} (ha : a.natAbs ≤ M₂)
    (hb : b.natAbs ≤ M₁) (hp : 4 * M₁ * M₂ < p) :
    (residueValues p a b M₁ M₂).card = (lineValues a b M₁ M₂).card := by
  have inj : Set.InjOn (fun t : ℤ => (t : ZMod p)) (lineValues a b M₁ M₂ : Set ℤ) := by
    intro x hx y hy he
    apply eq_of_cast_eq_of_natAbs_lt he
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    have hz' := abs_lineValue_le ha hb hz
    have hw' := abs_lineValue_le ha hb hw
    apply (Int.natAbs_sub_le _ _).trans_lt
    calc
      _ ≤ 2 * M₁ * M₂ + 2 * M₁ * M₂ := Nat.add_le_add hw' hz'
      _ = 4 * M₁ * M₂ := by ring
      _ < p := hp
  simpa only [residueValues, lineValues, image_image, Function.comp_def, lineValue,
    Int.cast_add, Int.cast_mul, Int.cast_natCast] using card_image_of_injOn inj

theorem coeff_bound_mod {a b : ℤ} {B M₁ M₂ p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : Nat.Coprime a.natAbs b.natAbs) (hM : M₁ ≤ M₂) (hlarge : 250000 * B ≤ M₂)
    (ha' : a.natAbs ≤ M₂) (hb' : b.natAbs ≤ M₁) (hp : 4 * M₁ * M₂ < p)
    (hcount : (residueValues p a b M₁ M₂).card ≤ B * M₁) :
    a.natAbs ≤ 500 * B ∧ b.natAbs ≤ 500 * B := by
  rw [card_residueValues ha' hb' hp] at hcount
  exact coeff_bound ha hb hc hM hlarge hcount

end Singmaster.Grid
