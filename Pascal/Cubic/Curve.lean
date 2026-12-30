module

public import Pascal.Cubic.MainTerm

@[expose] public section

noncomputable section
namespace Singmaster.Cubic

open Matrix
open scoped Matrix.Norms.Operator

def arg (y s : Vec) := (y - s) / (1+s)

theorem arg_eq {y s : Vec} (hs : ‖s‖ ≤ 1/16) :
    arg y s = y - s - s * arg y s := by
  ext i
  have h₀ := (norm_le_pi_norm s i).trans hs
  rw [Real.norm_eq_abs] at h₀
  have h₁ : 0 < 1 + s i := by linarith [(abs_le.mp h₀).1]
  simp only [arg, Pi.div_apply, Pi.add_apply, Pi.one_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

theorem bound_arg {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    (Φ : Vec →ₐ[ℝ] E) {y s : Vec} (hs : ‖s‖ ≤ 1/16)
    (hy' : ‖Φ y‖ ≤ 1/256) (hs' : ‖Φ s‖ ≤ 1/16) :
    ‖Φ (arg y s)‖ ≤ 1/4 := by
  have he := congrArg Φ (arg_eq (y:=y) hs)
  rw [map_sub, map_sub, map_mul] at he
  have h := calc
    ‖Φ (arg y s)‖ = ‖Φ y - Φ s - Φ s * Φ (arg y s)‖ := congrArg norm he
    _ ≤ ‖Φ y‖ + ‖Φ s‖ + (1/16)*‖Φ (arg y s)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hs' (norm_nonneg _))))
  linarith

theorem arg_bound {y s : Vec} (hy : ‖y‖ ≤ 1/256) (hs : ‖s‖ ≤ 1/16) :
    ‖arg y s‖ ≤ 1/4 := bound_arg (AlgHom.id ℝ Vec) hs hy hs

theorem arg_change {y s t : Vec} (hy : ‖y‖ ≤ 1/256) (hs : ‖s‖ ≤ 1/16) (ht : ‖t‖ ≤ 1/16) :
    ‖arg y s - arg y t‖ ≤ 2 * ‖s-t‖ := by
  have he : arg y s - arg y t = -(s-t) - s*(arg y s - arg y t) - (s-t)*arg y t := by
    rw [mul_sub, sub_mul]
    linear_combination (norm:=abel) arg_eq (y:=y) hs - arg_eq (y:=y) ht
  have h := calc
    ‖arg y s - arg y t‖ = ‖-(s-t) - s*(arg y s - arg y t) - (s-t)*arg y t‖ :=
      congrArg norm he
    _ ≤ ‖-(s-t)‖ + (1/16)*‖arg y s-arg y t‖ + ‖s-t‖*(1/4) := by
      apply (norm_sub_le _ _).trans
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
      · exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (arg_bound hy ht) (norm_nonneg _))
  rw [norm_neg] at h
  linarith [norm_nonneg (s-t)]

structure Curve where
  r : ℝ
  hr : 0 ≤ r
  hr' : r ≤ 1
  θ : ℝ
  hθ : |θ| ≤ 1
  η : ℝ
  hη : |η| ≤ 2
  h : ℝ
  hh : |h| ≤ 1/2^400
  c₁ : ℕ → ℝ
  c₂ : ℕ → ℝ
  c₃ : ℕ → ℝ
  hc₁ : Bdd c₁
  hc₂ : Bdd c₂
  hc₃ : Bdd c₃

namespace Curve

variable (C : Curve)

def tail (z s : Vec) : Vec :=
  series C.c₁ (arg 0 s) - series C.c₂ (arg z s) - series C.c₃ (arg ((-C.r) • z) s)

def err (z s : Vec) : Vec := C.h • ((1+s) * C.tail z s)

def out (z s : Vec) : Vec := mainTerm C.r z + C.err z s

def step (z s : Vec) : Vec := C.θ • z + C.η • C.out z s

theorem neg_r {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    (hz : ‖z‖ ≤ 1/256) : ‖(-C.r) • z‖ ≤ 1/256 := by
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg C.hr]
  exact (mul_le_of_le_one_left (norm_nonneg _) C.hr').trans hz

theorem tail_change {z s t : Vec} (hz : ‖z‖ ≤ 1/256)
    (hs : ‖s‖ ≤ 1/16) (ht : ‖t‖ ≤ 1/16) :
    ‖C.tail z s - C.tail z t‖ ≤ 48 * ‖s-t‖ := by
  have aux {c : ℕ → ℝ} (hc : Bdd c) {y : Vec} (hy : ‖y‖ ≤ 1/256) :
      ‖series c (arg y s) - series c (arg y t)‖ ≤ 16*‖s-t‖ := by
    have hb := arg_bound hy ht
    have he := series_change hc (arg_bound hy hs) (show ‖arg y t‖ ≤ 1/2 by linarith)
    linarith [arg_change hy hs ht]
  have h₁ := aux C.hc₁ (y:=0) (by simp)
  have h₂ := aux C.hc₂ hz
  have h₃ := aux C.hc₃ (C.neg_r hz)
  have sub (a b c d e f : Vec) :
      ‖a-b-c-(d-e-f)‖ ≤ ‖a-d‖ + ‖b-e‖ + ‖c-f‖ := by
    rw [show a-b-c-(d-e-f) = a-d-(b-e)-(c-f) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  unfold tail
  refine (sub _ _ _ _ _ _).trans ?_
  linarith

end Curve
end Singmaster.Cubic

