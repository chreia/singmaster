module

public import Pascal.Numeric.Nearby
public import Pascal.Products.Roots
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

/-!
# Directions of fixed shifts

Two equal binomial coefficients at a fixed displacement give a polynomial
relation in the two lower factorial arguments. The exact product identity
also bounds their ratio. At infinity the two endpoint estimates agree.
-/

@[expose] public section

namespace Singmaster.Directions

open Filter Topology
open Numeric.Nearby (exact_ratio upper_strict lower_strict)

/-- The first position has lower factorial arguments x and y. -/
def Shift (a b x y : ℕ) : Prop :=
  ∃ t : ℕ, Left t (x+y) x ∧ Left t (x+y+a) (x-b)

variable {a b x y : ℕ}

theorem Shift.range (h : Shift a b x y) : b < x ∧ x ≤ y := by
  obtain ⟨_,h₁,h₂⟩ := h
  have hp := h₂.1.1
  have hx := h₁.2
  omega

theorem Shift.factors (h : Shift a b x y) :
    (y+(a+b)).descFactorial (a+b) = (x+y+a).descFactorial a * x.descFactorial b := by
  have hx := h.range.1
  obtain ⟨_,h₁,h₂⟩ := h
  rw [show y+(a+b) = (x+y+a)-(x-b) by omega]
  exact exact_ratio h₁ h₂ rfl (by omega)

theorem Shift.upper (h : Shift a b x y) (hb : 0 < b) :
    y^(a+b) < (x+y)^a*x^b := by
  have hx := h.range.1
  exact upper_strict (by omega) (by omega) (by omega) hb
    (by rw [Nat.add_assoc, h.factors])

theorem Shift.lower (h : Shift a b x y) (hb : 0 < b) :
    (x+y)^a*(x-b)^b < (y+(a+b))^(a+b) := by
  have hx := h.range.1
  apply lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right (x+y) a) a))
  exact lower_strict (by omega) (by omega) hb (by omega)
    (by rw [Nat.sub_add_cancel hx.le, h.factors])

theorem Shift.bounded (h : Shift a b x y) (hb : 0 < b) :
    (y:ℝ)/x ∈ Set.Icc (1:ℝ) (2^a) := by
  obtain ⟨hx,hy⟩ := h.range
  have hx' : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hu : y < 2^a*x := by
    by_contra! he
    apply (h.upper hb).not_ge
    calc
      _ ≤ (2*y)^a * x^b :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = y^a*(2^a*x^b) := by rw [mul_pow]; ring
      _ ≤ y^a*((2^a)^b*x^b) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow hb.ne' _))
      _ ≤ y^a*y^b := by rw [← mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
      _ = y^(a+b) := (pow_add y a b).symm
  exact ⟨(one_le_div hx').mpr (by exact_mod_cast hy),
    (div_le_iff₀ hx').mpr (by exact_mod_cast hu.le)⟩

theorem Shift.squeeze (h : Shift a b x y) (hb : 0 < b) :
    ((y:ℝ)/x)^(a+b) ≤ (y/x+1:ℝ)^a ∧
      (y/x+1:ℝ)^a * (1-b/x:ℝ)^b ≤ (y/x+(↑(a+b):ℝ)/x:ℝ)^(a+b) := by
  have hx := h.range.1
  have hp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [add_comm ((y:ℝ)/x) 1, one_add_div hp.ne', one_sub_div hp.ne', ← add_div]
  constructor
  · rw [div_pow, div_pow, pow_add (x:ℝ), div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((x:ℝ)+y)^a * x^b * x^a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (h.upper hb).le) (by positivity)
      _ = _ := by ring
  · rw [div_pow, div_pow, div_pow, div_mul_div_comm, ← pow_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he := Nat.cast_le (α := ℝ) |>.mpr (h.lower hb).le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hx.le, Nat.cast_add] using he

theorem limit_equation {X Y : ℕ → ℕ} {r : ℝ} (hb : 0 < b)
    (h : ∀ i, Shift a b (X i) (Y i)) (hx : Tendsto X atTop atTop)
    (hr : Tendsto (fun i => (Y i:ℝ)/X i) atTop (𝓝 r)) :
    r^(a+b) = (r+1)^a := by
  have he (k : ℕ) : Tendsto (fun i => (k:ℝ)/X i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hx)
  have h₁ := hr.add (tendsto_const_nhds (x := (1:ℝ)))
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto' (hr.pow (a+b)) (h₁.pow a)
      fun i => ((h i).squeeze hb).1
  · have ht := le_of_tendsto_of_tendsto'
      ((h₁.pow a).mul (((tendsto_const_nhds (x := (1:ℝ))).sub (he b)).pow b))
      ((hr.add (he (a+b))).pow (a+b)) (fun i => ((h i).squeeze hb).2)
    simpa only [sub_zero, one_pow, mul_one, add_zero] using ht

/-- A sequence escaping all column bounds has a convergent direction. -/
theorem shift_limit_strict {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hinf : ¬ ∃ B : ℕ, ∀ x y : ℕ, Shift a b x y → x ≤ B) :
    ∃ X Y : ℕ → ℕ, ∃ r : ℝ, (∀ i, Shift a b (X i) (Y i)) ∧ Tendsto X atTop atTop ∧
      Tendsto (fun i => (Y i:ℝ)/X i) atTop (𝓝 r) ∧ 1 < r ∧ r^(a+b) = (r+1)^a := by
  have hs (i : ℕ) : ∃ x y, Shift a b x y ∧ i < x := by
    by_contra! h
    exact hinf ⟨i,h⟩
  choose X Y h hX using hs
  obtain ⟨r,hr,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq
    (x := fun i => (Y i:ℝ)/X i) (fun i => (h i).bounded hb)
  have hx : Tendsto (X ∘ φ) atTop atTop :=
    tendsto_atTop_mono (fun i => (hX (φ i)).le) hφ.tendsto_atTop
  have hv := limit_equation hb (fun i => h (φ i)) hx ht
  have hr' : 1 < r := by
    refine lt_of_le_of_ne hr.1 ?_
    rintro rfl
    rw [one_pow] at hv
    exact (one_lt_pow₀ (by norm_num : (1:ℝ) < 1+1) ha.ne').ne hv
  exact ⟨X ∘ φ,Y ∘ φ,r,fun i => h (φ i),hx,ht,hr',hv⟩

theorem shift_limit {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hinf : ¬ ∃ B : ℕ, ∀ x y : ℕ, Shift a b x y → x ≤ B) :
    ∃ X Y : ℕ → ℕ, ∃ r : ℝ, (∀ i, Shift a b (X i) (Y i)) ∧ Tendsto X atTop atTop ∧
      Tendsto (fun i => (Y i:ℝ)/X i) atTop (𝓝 r) ∧ 1 ≤ r ∧ r^(a+b) = (r+1)^a := by
  obtain ⟨X,Y,r,h,hx,ht,hr,hv⟩ := shift_limit_strict ha hb hinf
  exact ⟨X,Y,r,h,hx,ht,hr.le,hv⟩

open MvPolynomial
open Products (P P_natCast P_root map_P)

/-- The two coordinates are the lower index and its complementary index. -/
noncomputable def shiftCurve (a b : ℕ) : MvPolynomial (Fin 2) ℚ :=
  P (a+b) (X 1 + ↑(a+b)) - P a (X 0 + X 1 + (a : MvPolynomial (Fin 2) ℚ)) * P b (X 0)

theorem eval_shiftCurve (a b : ℕ) (x y : ℚ) :
    eval ![x,y] (shiftCurve a b) =
      P (a+b) (y + ↑(a+b)) - P a (x+y+a) * P b x := by
  simp only [shiftCurve, map_sub, map_mul, map_P, map_add, map_natCast, eval_X]
  rfl

theorem Shift.vanishes (h : Shift a b x y) :
    eval ![(x:ℚ),(y:ℚ)] (shiftCurve a b) = 0 := by
  rw [eval_shiftCurve, ← Nat.cast_add y, ← Nat.cast_add x, ← Nat.cast_add (x+y),
    P_natCast, P_natCast, P_natCast, h.factors, Nat.cast_mul, sub_self]

theorem shiftCurve_nonconstant (ha : 0 < a) (hb : 0 < b) (c : ℚ) :
    shiftCurve a b ≠ C c := by
  intro he
  have hz := eval_shiftCurve a b 0 (-↑(a+b))
  have h₀ := eval_shiftCurve a b 0 0
  have hr : P b (0:ℚ) = 0 := by simpa only [Nat.cast_zero] using P_root ℚ hb
  have hr' : P (a+b) (0:ℚ) = 0 := by
    simpa only [Nat.cast_zero] using P_root ℚ (Nat.add_pos_left ha b)
  rw [he, eval_C, neg_add_cancel, hr, hr', mul_zero, sub_zero] at hz
  rw [he, eval_C, hz, zero_add, P_natCast, hr, mul_zero, sub_zero] at h₀
  have hp : 0 < (a+b).descFactorial (a+b) := Nat.descFactorial_pos.mpr le_rfl
  exact (Nat.cast_ne_zero.mpr hp.ne') h₀.symm

theorem shift_polynomial {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ F : MvPolynomial (Fin 2) ℚ, F ≠ 0 ∧
      ∀ x y : ℕ, Shift a b x y → MvPolynomial.eval ![(x:ℚ),(y:ℚ)] F = 0 := by
  exact ⟨shiftCurve a b, by simpa only [map_zero] using shiftCurve_nonconstant ha hb 0,
    fun _ _ h => h.vanishes⟩

end Singmaster.Directions
