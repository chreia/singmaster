import New.Vojta.TangentVectors.Main
import Columns.Tangents

/-!
# Short tangent vectors on integral binary curves

The two rational coordinates are positive integers. At every finite
place each coordinate removes the possible pole in its logarithmic
tangent. At infinity the length bound controls the required component.
-/

noncomputable section
namespace Singmaster.Affine

open MvPolynomial Real

private def liftAt (i : Bool) (f : Polynomial ℤ) : MvPolynomial Bool ℤ :=
  Polynomial.aeval (X i : MvPolynomial Bool ℤ) f

private theorem lift_value (a : Bool → ℚ) (i : Bool) (x : ℕ)
    (ha : a i = (x:ℚ)) (f : Polynomial ℤ) :
    aeval a (liftAt i f) = ((f.eval (x:ℤ) : ℤ):ℚ) := by
  unfold liftAt
  induction f using Polynomial.induction_on with
  | C z =>
    rw [Polynomial.aeval_C,AlgHom.commutes,Polynomial.eval_C]
    simp
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,Polynomial.eval_add,Int.cast_add]
  | monomial k z hp =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul,hp,Polynomial.aeval_X,aeval_X,ha]
    conv_rhs => rw [Polynomial.eval_mul,Polynomial.eval_X,Int.cast_mul,Int.cast_natCast]

private theorem lift_derivative (a q : Bool → ℚ)
    (D : MvPolynomial Bool ℤ →ₗ[ℤ] ℚ)
    (hC : ∀ z : ℤ, D (C z) = 0) (hX : ∀ j, D (X j) = q j)
    (hm : ∀ P Q, D (P * Q) = D P * aeval a Q + aeval a P * D Q)
    (i : Bool) (x : ℕ) (ha : a i = (x:ℚ)) (f : Polynomial ℤ) :
    D (liftAt i f) = ((f.derivative.eval (x:ℤ) : ℤ):ℚ) * q i := by
  unfold liftAt
  induction f using Polynomial.induction_on with
  | C z =>
    rw [Polynomial.aeval_C,Polynomial.derivative_C,Polynomial.eval_zero,Int.cast_zero,zero_mul]
    exact hC z
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,map_add,Polynomial.eval_add,Int.cast_add,add_mul]
  | monomial k z hp =>
    rw [pow_succ,← mul_assoc,map_mul,hm,hp,Polynomial.aeval_X,hX,aeval_X,ha]
    conv_rhs => rw [Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_X,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    rw [show aeval a (Polynomial.aeval (X i : MvPolynomial Bool ℤ)
      (Polynomial.C z * Polynomial.X ^ k)) = _ from lift_value a i x ha _]
    ring

private theorem threshold {B : ℕ} (hB : 2 ≤ B) (t : ℝ) :
    ∃ C : ℕ, ∀ x : ℕ, C ≤ x →
      ∃ L : ℝ, B*L = log x ∧ L < log x ∧ t ≤ B*L ∧ (exp L)^B = x := by
  obtain ⟨C,hC⟩ := exists_nat_ge (exp t)
  refine ⟨C+2,fun x hx => ?_⟩
  have h1 : (1:ℝ) < x := by exact_mod_cast show 1 < x by omega
  have h2 : (1:ℝ) < B := by exact_mod_cast show 1 < B by omega
  let L := log x / B
  have hL : 0 < L := div_pos (log_pos h1) (by positivity)
  have e : (B:ℝ)*L = log x := mul_div_cancel₀ _ (by positivity)
  refine ⟨L,e,?_,?_,?_⟩
  · exact (lt_mul_of_one_lt_left hL h2).trans_eq e
  · rw [e,← exp_le_exp,exp_log (by positivity : (0:ℝ) < x)]
    exact hC.trans (Nat.cast_le.mpr (by omega))
  · rw [← exp_nat_mul,e,exp_log (by positivity : (0:ℝ) < x)]

open NumberField LogTangent Size

private theorem as_integer {a q : Bool → ℚ} {L : ℝ} (short : IsShort a L q)
    (i : Bool) (n : ℕ) (hn : 0 < n) (ha : a i = (n:ℚ)) :
    ∃ z : ℤ, (z:ℚ) = q i := by
  have hint : IsIntegral ℤ (q i) := by
    apply Place.isIntegral_iff_abs_finite_le_one.mpr
    intro w
    have habs : (Place.finite w).abs (a i) ≤ 1 := by
      rw [ha]
      exact Place.abs_finite_le_one_of_isIntegral w (isIntegral_natCast _)
    have h := (abs_mul_le_logTangentNorm (x := a) (ξ := q / a) (l := i) habs).trans
      (short (Place.finite w))
    have hne : a i ≠ 0 := by rw [ha]; positivity
    simpa only [Pi.div_apply,mul_div_cancel₀ _ hne,Place.arch_finite,Nat.cast_zero,
      zero_mul,exp_zero] using h
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨z,by simpa using hz⟩

private theorem arch_bound {a q : Bool → ℚ} {L : ℝ} (short : IsShort a L q)
    (i : Bool) (n : ℕ) (hn : 0 < n) (ha : a i = (n:ℚ)) {v : ℤ} (hv : (v:ℚ) = q i) :
    (v.natAbs:ℝ) ≤ exp L * n := by
  let w := Place.infinite Rat.infinitePlace
  have hord : w.ord (a i) = 0 := by simp [w,Place.ord]
  have h := (abs_le_logTangentNorm (x := a) (ξ := q / a) (l := i) hord).trans (short w)
  rw [Pi.div_apply,ha,← hv,map_div₀] at h
  simp only [w,Place.arch_infinite,Nat.cast_one,one_mul,Place.abs_infinite,
    InfinitePlace.map_natCast,InfinitePlace.map_intCast,Int.norm_eq_abs,
    ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at h
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp h

theorem integralTangents : IntegralTangents := by
  intro f g B hB
  let P := liftAt true f - liftAt false g
  let D := P.totalDegree + (∑ m ∈ P.support, (P.coeff m).natAbs) + 2
  have hd : Fintype.card Bool ≤ D := by simp [D]
  have hp : PolySizeLE D P := by
    refine ⟨?_,le_trans ?_ D.lt_two_pow_self.le⟩ <;> dsimp [D] <;> omega
  let K : ℕ := 2 ^ (2 ^ 160 * B ^ 2 * D ^ 13)
  obtain ⟨C,hC⟩ := threshold hB (2^K * degreeDiscrError ℚ K)
  refine ⟨C,fun x y hx hy hyx hxy => ?_⟩
  obtain ⟨L,hL,hlt,ht,he⟩ := hC x hx
  let a : Bool → ℚ := fun i => if i then x else y
  have hx' : 0 < x := hy.trans_le hyx
  have height_le (i : Bool) : absLogHeight₁ (a i) ≤ B*L := by
    rw [hL]
    cases i
    · change absLogHeight₁ (y:ℚ) ≤ log x
      rw [absLogHeight₁_natCast]
      exact log_le_log (by positivity) (Nat.cast_le.mpr hyx)
    · exact (absLogHeight₁_natCast _).le
  have high : L < absLogHeight₁ (a true) := by
    change L < absLogHeight₁ (x:ℚ)
    rwa [absLogHeight₁_natCast]
  obtain ⟨q,hq,hne,hs⟩ := exists_ne_zero_isShort hd (le_refl K) height_le ht high
  have ev : aeval a P = 0 := by
    dsimp [P]
    rw [map_sub,lift_value a true x rfl,lift_value a false y rfl,hxy,sub_self]
  have der := mem_relationTangentSpace.mp hq P hp ev
  have der_eq (i : Bool) (n : ℕ) (ha : a i = (n:ℚ)) (p : Polynomial ℤ) :=
    lift_derivative a q (derivAlong a q) (derivAlong_C a q) (derivAlong_X a q)
      (derivAlong_mul a q) i n ha p
  dsimp [P] at der
  rw [map_sub,der_eq true x rfl,der_eq false y rfl] at der
  obtain ⟨u,hu⟩ := as_integer hs true x hx' rfl
  obtain ⟨v,hv⟩ := as_integer hs false y hy rfl
  refine ⟨u,v,?_,?_,?_⟩
  · by_contra! h
    apply hne
    funext i
    cases i
    · rw [← hv,h.2,Int.cast_zero]; rfl
    · rw [← hu,h.1,Int.cast_zero]; rfl
  · rw [← hu,← hv] at der
    exact_mod_cast sub_eq_zero.mp der
  · have hbound := pow_le_pow_left₀ (by positivity) (arch_bound hs false y hy rfl hv) B
    rw [mul_pow,he] at hbound
    exact_mod_cast hbound

end Singmaster.Affine

#print axioms Singmaster.Affine.integralTangents

