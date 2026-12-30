module

public import Columns.Values
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tangent at a collision

A critical value exclusive to the first polynomial gives a nonconstant
factor of its derivative. At any integral collision, every integral
tangent has its second component divisible by the value of this
factor up to a bounded denominator.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine.Column

open Polynomial

abbrev ratPoly (g : ℤ[X]) := g.map (Int.castRingHom ℚ)

private theorem at_real (g : ℤ[X]) :
    (ratPoly g).map (Rat.castHom ℝ) = realPoly g := by
  rw [ratPoly,Polynomial.map_map]
  exact congrArg (fun f : ℤ →+* ℝ => g.map f) (RingHom.ext_int _ _)

private theorem at_int (g : ℤ[X]) (x : ℤ) :
    (ratPoly g).eval (x:ℚ) = ((g.eval x : ℤ) : ℚ) := by
  rw [ratPoly,eval_map,eval₂_at_intCast]
  simp


private theorem factor (F G : ℤ[X]) (hF : F ≠ 0) {ξ : ℝ}
    (hξ : (realPoly F).eval ξ = 0) (hG : (realPoly G).eval ξ ≠ 0) :
    ∃ T A B : ℚ[X], 0 < T.natDegree ∧
      ∀ (x u v w : ℤ), F.eval x ≠ 0 → G.eval x * v = F.eval x * (w*u) →
        (v:ℚ) = T.eval (x:ℚ) * (A.eval (x:ℚ)*v + B.eval (x:ℚ)*(w*u)) := by
  classical
  let D := EuclideanDomain.gcd (ratPoly F) (ratPoly G)
  let A := EuclideanDomain.gcdA (ratPoly F) (ratPoly G)
  let B := EuclideanDomain.gcdB (ratPoly F) (ratPoly G)
  have hAB : D = ratPoly F * A + ratPoly G * B :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  obtain ⟨T,hT : ratPoly F = D*T⟩ := EuclideanDomain.gcd_dvd_left (ratPoly F) (ratPoly G)
  obtain ⟨U,hU : ratPoly G = D*U⟩ := EuclideanDomain.gcd_dvd_right (ratPoly F) (ratPoly G)
  have hT' : T ≠ 0 := by
    intro he
    apply hF
    apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    rw [show F.map (Int.castRingHom ℚ) = D*T from hT,he,mul_zero,Polynomial.map_zero]
  have hT'' : (T.map (Rat.castHom ℝ)).IsRoot ξ := by
    rw [← at_real,hT,Polynomial.map_mul,eval_mul] at hξ
    rw [← at_real,hU,Polynomial.map_mul,eval_mul] at hG
    exact (mul_eq_zero.mp hξ).resolve_left (left_ne_zero_of_mul hG)
  refine ⟨T,A,B,?_,?_⟩
  · have h := natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_root (Polynomial.map_ne_zero hT') hT'')
    exact lt_of_lt_of_le h natDegree_map_le
  intro x u v w hx heq
  have ht := congrArg (fun p : ℚ[X] => p.eval (x:ℚ)) hT
  have hab := congrArg (fun p : ℚ[X] => p.eval (x:ℚ)) hAB
  simp only [eval_mul,eval_add,at_int] at ht hab
  have heq' : ((G.eval x : ℤ) : ℚ) * v = ((F.eval x : ℤ) : ℚ) * (w*u) := by exact_mod_cast heq
  have hd : D.eval (x:ℚ) ≠ 0 := by
    have hx' : ((F.eval x : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hx
    rw [ht] at hx'
    exact left_ne_zero_of_mul hx'
  apply mul_left_cancel₀ hd
  calc
    D.eval (x:ℚ) * v = ((F.eval x : ℤ) : ℚ) * (A.eval (x:ℚ)*v) +
        B.eval (x:ℚ) * (((G.eval x : ℤ) : ℚ)*v) := by rw [hab]; ring
    _ = D.eval (x:ℚ) * (T.eval (x:ℚ) * (A.eval (x:ℚ)*v + B.eval (x:ℚ)*(w*u))) := by rw [heq',ht]; ring

private theorem denominator (T : ℚ[X]) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ℤ, ∃ j : ℤ, T.eval (x : ℚ)*d = (j:ℚ) := by
  induction T using Polynomial.induction_on' with
  | add A B ha hb =>
    obtain ⟨a,ha,hA⟩ := ha
    obtain ⟨b,hb,hB⟩ := hb
    refine ⟨a*b,Nat.mul_pos ha hb,fun x => ?_⟩
    obtain ⟨i,hi⟩ := hA x
    obtain ⟨j,hj⟩ := hB x
    refine ⟨i*b+j*a,?_⟩
    rw [eval_add]
    push_cast
    rw [← hi,← hj]
    ring
  | monomial n q =>
    refine ⟨q.den,q.den_pos,fun x => ⟨q.num*x^n,?_⟩⟩
    rw [eval_monomial]
    push_cast
    rw [← q.mul_den_eq_num]
    ring


private theorem int_norm (x : ℤ) : ‖(x:ℚ)‖ = (x.natAbs:ℝ) := by
  rw [← Rat.norm_cast_real,Rat.cast_intCast,Real.norm_eq_abs,← Int.cast_abs,
    ← Int.natCast_natAbs,Int.cast_natCast]

private theorem nat_norm (x : ℕ) : ‖(x:ℚ)‖ = (x:ℝ) := by
  rw [← Rat.norm_cast_real,Rat.cast_natCast,Real.norm_eq_abs,Nat.abs_cast]

private theorem growth (T : ℚ[X]) (ht : 0 < T.natDegree) :
    ∃ C M : ℕ, ∀ x : ℕ, M ≤ x → (x:ℝ) ≤ C * ‖T.eval (x:ℚ)‖ := by
  have hdeg : (X:ℚ[X]).degree ≤ T.degree := by
    rw [degree_X,degree_eq_natDegree (ne_zero_of_natDegree_gt ht)]
    exact_mod_cast ht
  obtain ⟨c,hc⟩ := (isBigO_atTop_of_degree_le (X:ℚ[X]) T hdeg).bound
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.mp hc
  obtain ⟨C,hC⟩ := exists_nat_ge c
  obtain ⟨M,hM⟩ := exists_nat_ge m
  refine ⟨C,M,fun x hx => ?_⟩
  have h := hm (x:ℚ) (hM.trans (Nat.cast_le.mpr hx))
  simp only [eval_X,nat_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))


private theorem lower (T A B : ℚ[X]) (ht : 0 < T.natDegree) :
    ∃ C M : ℕ, ∀ (x : ℕ) (u v w : ℤ), M ≤ x → v ≠ 0 →
      (v:ℚ) = T.eval (x:ℚ) * (A.eval (x:ℚ)*v + B.eval (x:ℚ)*(w*u)) →
      x ≤ C*v.natAbs := by
  obtain ⟨C,M,hC⟩ := growth T ht
  obtain ⟨a,ha,hA⟩ := denominator A
  obtain ⟨b,hb,hB⟩ := denominator B
  refine ⟨C*a*b,M,fun x u v w hx hv he => ?_⟩
  obtain ⟨i,hi⟩ := hA x
  obtain ⟨j,hj⟩ := hB x
  simp only [Int.cast_natCast] at hi hj
  let z : ℤ := i*v*b+j*(w*u)*a
  have hz : T.eval (x:ℚ) * (z:ℚ) = (v:ℚ)*a*b := by
    dsimp [z]
    push_cast
    rw [← hi,← hj]
    conv_rhs => rw [he]
    ring
  have hz' : z ≠ 0 := by
    have h : (v:ℚ)*a*b ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hv) (by positivity)) (by positivity)
    intro e
    rw [e,Int.cast_zero,mul_zero] at hz
    exact h hz.symm
  have h1 : 1 ≤ ‖(z:ℚ)‖ := by
    rw [int_norm]
    exact_mod_cast Int.natAbs_pos.mpr hz'
  have le : (x:ℝ) ≤ (C*a*b:ℝ)*v.natAbs := by
    calc
      _ ≤ C*‖T.eval (x:ℚ)‖ := hC x hx
      _ ≤ C*(‖T.eval (x:ℚ)‖*‖(z:ℚ)‖) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg _) h1) (by positivity)
      _ = _ := by
        rw [← norm_mul,hz,norm_mul,norm_mul,int_norm]
        simp only [nat_norm]
        ring
  exact_mod_cast le


theorem tangent_lower {f g : ℤ[X]} (hf : f.natDegree ≠ 0) (hg : g.natDegree ≠ 0)
    {ξ : ℝ} (hξ : (realPoly f).derivative.eval ξ = 0)
    (hc : (realPoly (critical g)).eval ((realPoly f).eval ξ) ≠ 0) :
    ∃ C M : ℕ, ∀ (x y : ℕ) (u v : ℤ), M ≤ x → v ≠ 0 →
      f.derivative.eval (x:ℤ) ≠ 0 → f.eval (x:ℤ) = g.eval (y:ℤ) →
      f.derivative.eval (x:ℤ) * u = g.derivative.eval (y:ℤ) * v →
      x ≤ C*v.natAbs := by
  rw [derivative_map] at hξ
  let G := (critical g).comp f
  have hG : (realPoly G).eval ξ ≠ 0 := by
    dsimp [realPoly,G]
    rw [Polynomial.map_comp,eval_comp]
    exact hc
  obtain ⟨T,A,B,ht,hfac⟩ := factor f.derivative G (derivative_ne_zero.mpr hf) hξ hG
  obtain ⟨C,M,hlo⟩ := lower T A B ht
  refine ⟨C,M,fun x y u v hx hv hder heq htan => ?_⟩
  obtain ⟨w,hw⟩ := derivative_dvd g hg (y:ℤ)
  have hw' : G.eval (x:ℤ) * v = f.derivative.eval (x:ℤ) * (w*u) := by
    dsimp [G]
    rw [eval_comp,heq,hw]
    calc
      _ = w * (g.derivative.eval (y:ℤ) * v) := by ring
      _ = _ := by rw [← htan]; ring
  apply hlo x u v w hx hv
  simpa only [Int.cast_natCast] using hfac x u v w hder hw'

end Singmaster.Affine.Column

