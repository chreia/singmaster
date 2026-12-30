module

public import Pascal.Grid.LineCount

/-!
# From a grid incidence to a small integer line

The coefficient bound for translates is valid in any extension of the
residue field. A sufficiently large characteristic then turns a line
through a mark and a target into a relation between the original rows.
-/

@[expose] public section

namespace Singmaster.Grid

open Finset

/-- The constants of the translates, with the same additive shift at all points omitted. -/
def fieldValues {K : Type*} [Ring K] [DecidableEq K] (a b : K)
    (M₁ M₂ : ℕ) : Finset K :=
  (shiftBox M₁ M₂).image fun z => a * z.1 + b * z.2

variable {K : Type*} [CommRing K] {p : ℕ} [CharP K p]

theorem card_fieldValues [DecidableEq K] (a b : ℤ) (M₁ M₂ : ℕ) :
    (fieldValues (a : K) (b : K) M₁ M₂).card =
      (residueValues p a b M₁ M₂).card := by
  simpa only [fieldValues, residueValues, image_image, Function.comp_def,
    map_add, map_mul, map_intCast, map_natCast] using
    card_image_of_injective (residueValues p a b M₁ M₂) (ZMod.castHom_injective K)

theorem coeff_bound_field [DecidableEq K] {a b : ℤ} {B M₁ M₂ : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : Nat.Coprime a.natAbs b.natAbs)
    (hM : M₁ ≤ M₂) (hlarge : 250000 * B ≤ M₂)
    (ha' : a.natAbs ≤ M₂) (hb' : b.natAbs ≤ M₁) (hp : 4 * M₁ * M₂ < p)
    (hcount : (fieldValues (a : K) (b : K) M₁ M₂).card ≤ B * M₁) :
    a.natAbs ≤ 500 * B ∧ b.natAbs ≤ 500 * B := by
  rw [card_fieldValues (p := p)] at hcount
  exact coeff_bound_mod ha hb hc hM hlarge ha' hb' hp hcount

/-- Absolute values of the coefficients turn the homogeneous integer relation
into an equality of products of natural numbers. -/
theorem lift_products {a b : ℤ} {X Y : ℕ}
    (hline : (a : K) * X + (b : K) * Y = 0)
    (hp : a.natAbs * X + b.natAbs * Y < p) :
    a.natAbs * X = b.natAbs * Y := by
  have hc : ((a * X + b * Y : ℤ) : K) = 0 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hline
  have hd := (CharP.intCast_eq_zero_iff K p _).mp hc
  have hs : (a * X + b * Y : ℤ).natAbs < p := by
    apply (Int.natAbs_add_le _ _).trans_lt
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hp
  have eq : a * X = -(b * Y) := eq_neg_of_add_eq_zero_left
    (eq_zero_of_dvd_of_natAbs_lt hd hs)
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] using
    congrArg Int.natAbs eq

/-- An equality between two translated and marked rows yields the two
one-sided bounds required by the uniform sparse counting argument. -/
theorem nearLine_of_products {A B C M n N u v i j : ℕ}
    (hA : 0 < A) (hB : 0 < B) (ha : A ≤ C) (hb : B ≤ C)
    (hi : i ≤ n) (hj : j ≤ N)
    (hi' : i ≤ M) (hj' : j ≤ M) (hu : u ≤ M) (hv : v ≤ M)
    (heq : A * (n + u - i) = B * (N + v - j)) :
    NearLine (2 * C) M n N (A, B) := by
  have hi₁ := Nat.sub_add_cancel (show i ≤ n + u by omega)
  have hj₁ := Nat.sub_add_cancel (show j ≤ N + v by omega)
  have h₁ := congrArg (fun x => A * x) hi₁
  have h₂ := congrArg (fun x => B * x) hj₁
  simp only [Nat.mul_add] at h₁ h₂
  have hu₁ := Nat.mul_le_mul ha hu
  have hv₁ := Nat.mul_le_mul hb hv
  have hi₂ := Nat.mul_le_mul ha hi'
  have hj₂ := Nat.mul_le_mul hb hj'
  unfold NearLine
  simp only [Nat.mul_assoc]
  omega

/-- Characteristic threshold for a line of bounded height through a mark and
a translated target. The first bound handles the shifts, the second the target. -/
def lineThreshold (B M₁ M₂ n N : ℕ) : ℕ :=
  max (4 * M₁ * M₂) (500 * B * (n + M₁) + 500 * B * (N + M₂))

theorem nearLine_of_grid_line [DecidableEq K]
    {a b : ℤ} {B M₁ M₂ n N u v i j : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : Nat.Coprime a.natAbs b.natAbs)
    (hM : M₁ ≤ M₂) (hlarge : 250000 * B ≤ M₂)
    (ha' : a.natAbs ≤ M₂) (hb' : b.natAbs ≤ M₁)
    (hp : lineThreshold B M₁ M₂ n N < p)
    (hcount : (fieldValues (a : K) (b : K) M₁ M₂).card ≤ B * M₁)
    (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hi : i ≤ M₁) (hj : j ≤ M₂) (hu : u ≤ M₁) (hv : v ≤ M₂)
    (hline : (a : K) * (n + u : ℕ) + (b : K) * (N + v : ℕ) =
      (a : K) * i + (b : K) * j) :
    NearLine (1000 * B) M₂ n N (a.natAbs, b.natAbs) := by
  obtain ⟨hp₁,hp₂⟩ := max_lt_iff.mp hp
  obtain ⟨h₁,h₂⟩ := coeff_bound_field ha hb hc hM hlarge ha' hb' hp₁ hcount
  have hh : (a : K) * (n + u - i : ℕ) + (b : K) * (N + v - j : ℕ) = 0 := by
    rw [Nat.cast_sub (show i ≤ n + u by omega), Nat.cast_sub (show j ≤ N + v by omega),
      mul_sub, mul_sub, sub_add_sub_comm, hline, sub_self]
  have hs : a.natAbs * (n + u - i) + b.natAbs * (N + v - j) < p :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul h₁ (by omega))
      (Nat.mul_le_mul h₂ (by omega))) hp₂
  rw [show 1000 * B = 2 * (500 * B) by omega]
  exact nearLine_of_products (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb)
    h₁ h₂ (hi.trans hn) (hj.trans hN) (hi.trans hM) hj (hu.trans hM) hv
    (lift_products hh hs)

/-- Restore the original lower index after an enlargement by a factor at most two. -/
theorem nearLine_shrink {C M m n N : ℕ} {v : ℕ × ℕ}
    (hm : M ≤ 2 * m) (h : NearLine C M n N v) : NearLine (2 * C) m n N v := by
  have ht : C * M ≤ 2 * C * m := by
    calc
      _ ≤ C * (2 * m) := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
  unfold NearLine at h ⊢
  omega

end Singmaster.Grid
