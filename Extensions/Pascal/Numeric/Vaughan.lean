module

public import Pascal.Numeric.Lambda
public import Pascal.Numeric.VaughanBound
public import Pascal.Numeric.Bilinear

/-!
# Cancellation for the von Mangoldt weights

Vaughan's identity is used with the same cutoff P^(1/4) in the two factors.
In the Type II term, we group the constant arithmetic function with the
large von Mangoldt coefficients. Its convolution lies between zero and
the logarithm, leaving coefficients of absolute value at most one on the
Möbius side.
-/

@[expose] public section

namespace Singmaster.Numeric

open Vaughan

theorem lambdaCancel {T : ℕ} {P : ℝ} (s : Scale T P) (h : IntCancel T P) :
    LambdaCancel T P := by
  intro a b j l hj hl htj htl ha ha' hb
  have d : Data T P a b j l := ⟨s,h,hj,hl,htj,htl,ha,ha',hb⟩
  apply lambda_bound d
  intro V hV hV'
  exact bilinear s h hj hl htj htl ha ha' hb hV hV'
    (vB P) (vC P) (t2_abs_vB_le P) (dyad_right s hV')

end Singmaster.Numeric
